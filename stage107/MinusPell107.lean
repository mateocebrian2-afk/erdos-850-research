import PellIndex107

/-! A support obstruction for the negative Pell equation when the
larger coordinate is a multiple of the smaller one. -/
namespace Stage107
open Stage96
set_option maxHeartbeats 2200000

private theorem forbiddenIndex107 {w c g p j : ℕ} (hw : 0<w)
    (hc : c=2*w^2+1) (hg : c^2=g+1) (hp : p.Prime) (hj : p=2*j+1)
    (hs : ∀ q : ℕ, q.Prime → q∣factor107 c g j → q∣w) : False := by
  let f := factor107 c g j
  have hh : p<f := hj.symm ▸ growsPell107 (g:=g) (by nlinarith : 1<c)
    (show 0<j by have := hp.two_le; omega)
  have he : f ≡ p [MOD w^2] := hj.symm ▸ modPell107 hc hg j
  have hq (q : ℕ) (hq : q.Prime) (hd : q∣f) : q=p := by
    have hu := hs q hq hd
    have hv := (he.dvd_iff (hu.trans (dvd_pow_self _ (by decide : 2≠0)))).mp hd
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hv
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show f≠1 by have := hp.two_le; omega)
  obtain rfl := hq r hr hrd
  obtain ⟨v,hv⟩ := hrd
  have hv1 : v≠1 := by intro h; rw [h,mul_one] at hv; omega
  obtain ⟨s,hsp,hsv⟩ := Nat.exists_prime_and_dvd hv1
  have hpd : s∣f := by rw [hv]; exact dvd_mul_of_dvd_right hsv _
  have hsr := hq s hsp hpd
  subst s
  have h2 : r^2∣f := by rw [hv,pow_two]; exact mul_dvd_mul (dvd_refl _) hsv
  have hd := (he.dvd_iff (pow_dvd_pow_of_dvd (hs r hr hpd) 2)).mp h2
  have := Nat.le_of_dvd hr.pos hd
  nlinarith [hr.two_le]

theorem minusPell107 {w N z : ℕ} (hw : 0<w) (hn : w<N) (hd : w∣N)
    (he : N^2+1=(w^2+1)*z^2) :
    ∃ p : ℕ, p.Prime ∧ p∣N ∧ ¬p∣w := by
  by_contra! hs
  let c := 2*w^2+1
  let g := 4*w^2*(w^2+1)
  have hc : 1<c := by unfold c; nlinarith
  have hg : c^2=g+1 := by unfold c g; ring
  obtain ⟨a,ha⟩ := hd
  have hE : (2*N^2+1)^2=g*(a*z)^2+1 := by
    unfold g
    rw [ha] at he ⊢
    linarith only [congrArg (4*w^2*a^2* ·) he]
  obtain ⟨k,hk,_⟩ := pellPowers96 hc hg hE
  have hk1 : 1<k := by
    by_contra! ht
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · rw [cosZero96] at hk
      nlinarith
    rw [cosOne96] at hk
    unfold c at hk
    nlinarith
  have ho : ¬2∣k := by
    rintro ⟨j,rfl⟩
    have hv := evenPell107 hg j
    rw [←hk] at hv
    have h : N<cos96 c g j := by nlinarith
    nlinarith [show N+1≤cos96 c g j from h]
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk1.ne'
  have hj : p=2*(p/2)+1 := by
    have hh : ¬2∣p := fun h => ho (h.trans hpk)
    omega
  let j := p/2
  let b := w*factor107 c g j
  have ht : cos96 c g p=2*b^2+1 := by
    conv_lhs => rw [hj]
    exact oddPell107 rfl hg j
  have hh := dividesPell107 hg hpk ht
  rw [←hk] at hh
  have hm : 2*b^2∣2*N^2 := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hh)
  have hb : b∣N := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hm)
  exact forbiddenIndex107 hw rfl hg hp hj fun q hq hdq =>
    hs q hq ((dvd_mul_of_dvd_right hdq w).trans hb)
end Stage107
