import Global111

/-! The two endpoint rows as one family of quadratics. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2400000

theorem dataOuter112 {x y u v i : ℕ} (hx : 0<x) (hxy : x<y)
    (he : v*(y-x)=u*block95 x) (hi : i=0 ∨ i=2) :
    ∃ m : ℕ, (m=x+i+3 ∨ m+3=x+i) ∧
      v*(y+i)=(x+i)*((2*u+v)+u*((x+i)*m)) := by
  have hh : v*y=u*(x*(x+1)*(x+2))+v*x := by
    rw [←show v*(y-x)=u*(x*(x+1)*(x+2)) from he,←mul_add,Nat.sub_add_cancel hxy.le]
  rcases hi with rfl|rfl
  · exact ⟨x+3,Or.inl rfl,by linarith only [hh]⟩
  refine ⟨x-1,Or.inr (by omega),?_⟩
  have h := congrArg (fun z : ℕ => u*(x+2)*(x+2)*z) (show x-1+1=x by omega)
  linarith only [hh,h]

theorem boostOuter112 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i=0 ∨ i=2) :
    ∃ p : ℕ, rise106 x y i p 1 ∧ (p=3 → (x+i).factorization p+1<(y+i).factorization p) := by
  have hd : ¬y+i∣3*(x+i) := by
    rintro ⟨k,hk⟩
    have hk0 : 0<k := Nat.pos_of_mul_pos_left (a:=y+i) (by omega)
    have hk3 : k<3 := Nat.lt_of_mul_lt_mul_left (show (y+i)*k<(y+i)*3 by omega)
    obtain ⟨q,hq,hq2,hqx⟩ : ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣x+1 := by
      obtain ⟨a,b,ha,hb,hab,ha',hb'⟩ := twoPrimes98 hx hxy hs (i:=1) (by decide)
      by_cases h : a=2
      · exact ⟨b,hb,by omega,hb'⟩
      exact ⟨a,ha,h,ha'⟩
    have hdq : q∣y-x := by
      simpa using Nat.dvd_sub ((hs 1 (by decide) q hq).mp hqx) hqx
    have hqn : ¬q∣x+i := by
      intro h
      exact hq2 (shared106 (by decide : 1≤2) (by omega : i≤2) (by omega) hq hqx h).1
    have hh : q∣(3-k)*(x+i) := by
      have h := congrArg (fun z => z*k) (show y+i=y-x+(x+i) by omega)
      have ht : (3-k)*(x+i)=(y-x)*k := by
        rw [Nat.sub_mul]
        have he' : 3*(x+i)=(y-x)*k+k*(x+i) := by linarith only [hk,h]
        omega
      rw [ht]
      exact dvd_mul_of_dvd_left hdq _
    have := Nat.le_of_dvd (show 0<3-k by omega) ((hq.dvd_mul.mp hh).resolve_right hqn)
    have := hq.two_le
    omega
  obtain ⟨p,hp,h⟩ : ∃ p : ℕ, p.Prime ∧ (3*(x+i)).factorization p < (y+i).factorization p := by
    by_contra! h
    exact hd ((Nat.factorization_prime_le_iff_dvd (by omega) (by omega)).mp h)
  rw [Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply] at h
  have hpy := (hp.dvd_iff_one_le_factorization (by omega : y+i≠0)).mpr (by omega)
  refine ⟨p,⟨hp,(hs i (by omega) p hp).mpr hpy,by omega⟩,?_⟩
  intro hp3
  have := hp.factorization_pos_of_dvd (by decide : (3:ℕ)≠0) (show p∣3 by rw [hp3])
  omega

end Stage112
