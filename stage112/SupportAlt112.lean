import ModelAlt112

/-! The two coprime blocks retain the supports of both sides of the
center and of both endpoint products, including primes dividing v. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

theorem supportAlt112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ g d n H L Q : ℕ, 0<g ∧ 0<d ∧ d<n ∧ 0<H ∧ 0<L ∧ L<Q ∧
      d.Coprime n ∧ d.Coprime L ∧ H.Coprime g ∧
      x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧ v=d*L ∧ x*(x+2)=L*H ∧
      y*(y+2)=Q*H ∧ Q=L+u*(n+d)*g^2 ∧
      d^2*Q=L*n^2+u*(n+d) ∧ u*d^2*g^2+v=L*n+u ∧
      d*Q=2*u+v+u*H*(2*L+d*u*g^2) ∧ d*Q=u+n*(u*d*g^2+L) ∧
      (∀ p : ℕ, p.Prime → (p∣d ∨ p∣n) → p∣g) ∧
      (∀ p : ℕ, p.Prime → (p∣L ∨ p∣Q) → p∣H) ∧
      (∀ p : ℕ, p.Prime → p∣n → p∣u-v+(v-u)) ∧
      (∀ p : ℕ, p.Prime → p∣Q → p∣2*u+v) := by
  obtain ⟨g,d,n,H,L,Q,hg,hd,hdn,hH,hl,_,hcn,hcl,hHg,ex,ey,en,ev,eX,eY,eQ,eF,eg⟩ :=
    modelAlt112 hx hxy hu hv hc he
  have hins (p : ℕ) (hp : p.Prime) (h : p∣d ∨ p∣n) : p∣g := by
    rcases h with h|h
    · have h' := (hs 1 (by decide) p hp).mp (by rw [ex];exact dvd_mul_of_dvd_left h _)
      rw [ey] at h'
      exact (hp.dvd_mul.mp h').resolve_left (fun hn => hp.not_dvd_one
        (by simpa only [hcn.gcd_eq_one] using Nat.dvd_gcd h hn))
    have h' := (hs 1 (by decide) p hp).mpr (by rw [ey];exact dvd_mul_of_dvd_left h _)
    rw [ex] at h'
    exact (hp.dvd_mul.mp h').resolve_left (fun hp' => hp.not_dvd_one
      (by simpa only [hcn.gcd_eq_one] using Nat.dvd_gcd hp' h))
  have houts (p : ℕ) (hp : p.Prime) (h : p∣L ∨ p∣Q) : p∣H := by
    have hpx : p∣x*(x+2) := by
      rcases h with h|h
      · rw [eX];exact dvd_mul_of_dvd_left h _
      have hpy : p∣y*(y+2) := by rw [eY];exact dvd_mul_of_dvd_left h _
      rcases hp.dvd_mul.mp hpy with hy|hy
      · exact dvd_mul_of_dvd_left ((hs 0 (by decide) p hp).mpr hy) _
      exact dvd_mul_of_dvd_right ((hs 2 (by decide) p hp).mpr hy) _
    have hpd : p∣y-x := by
      rcases hp.dvd_mul.mp hpx with hx'|hx'
      · exact Nat.dvd_sub ((hs 0 (by decide) p hp).mp hx') hx'
      rw [show y-x=y+2-(x+2) by omega]
      exact Nat.dvd_sub ((hs 2 (by decide) p hp).mp hx') hx'
    have hpg : ¬p∣g := by
      intro h'
      have h' : p∣x+1 := by rw [ex];exact dvd_mul_of_dvd_right h' _
      apply hp.not_dvd_one
      rcases hp.dvd_mul.mp hpx with hx'|hx'
      · simpa using Nat.dvd_sub h' hx'
      simpa using Nat.dvd_sub hx' h'
    have hdx : y-x=u*H*g := by rw [en,add_mul] at ey;omega
    rw [hdx] at hpd
    rcases hp.dvd_mul.mp ((hp.dvd_mul.mp hpd).resolve_right hpg) with hpu|hpH
    · rw [eX] at hpx
      exact (hp.dvd_mul.mp hpx).resolve_left (fun hpl => hp.not_dvd_one
        (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd hpu (show p∣v by rw [ev];exact dvd_mul_of_dvd_right hpl _)))
    exact hpH
  have eq1 : d*Q=2*u+v+u*H*(2*L+d*u*g^2) := by
    have hsq : L*H+1=d^2*g^2 := by rw [←eX,←mul_pow,←ex];ring
    rw [eQ,en,ev]
    linarith only [congrArg (u * ·) hsq]
  have eq2 : d*Q=u+n*(u*d*g^2+L) := by
    apply Nat.mul_left_cancel hd
    rw [ev] at eg
    linarith only [eF,congrArg (n * ·) eg]
  have hLQ : L<Q := by rw [eQ];exact Nat.lt_add_of_pos_right (by positivity)
  refine ⟨g,d,n,H,L,Q,hg,hd,hdn,hH,hl,hLQ,hcn,hcl,hHg,ex,ey,en,ev,eX,eY,eQ,eF,eg,eq1,
    eq2,hins,houts,?_,?_⟩
  · intro p hp hpn
    have hpd := dvd_mul_of_dvd_right (dvd_pow (hins p hp (Or.inr hpn)) (by decide : 2≠0)) (u*d^2)
    have hpl := dvd_mul_of_dvd_right hpn L
    rcases le_total u v with hle|hle
    · rw [Nat.sub_eq_zero_of_le hle,zero_add,show v-u=L*n-u*d^2*g^2 by omega]
      exact Nat.dvd_sub hpl hpd
    rw [Nat.sub_eq_zero_of_le hle,add_zero,show u-v=u*d^2*g^2-L*n by omega]
    exact Nat.dvd_sub hpd hpl
  · intro p hp hpQ
    have hh := dvd_mul_of_dvd_right hpQ d
    rw [eq1] at hh
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (houts p hp (Or.inr hpQ)) u) _)).mp hh

end Stage112
