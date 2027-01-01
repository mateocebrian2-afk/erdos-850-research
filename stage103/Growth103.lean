import Jumps103
import SpanBand103
import NoCube103

/-! No single integer interval of length three contains the scaled
multiplicity ratios at all three positions. -/
namespace Stage103
open Stage98 Stage95 Stage96
set_option maxHeartbeats 1500000

private theorem unpower103 {a b r : ℕ} (ha : 0<a) (hb : 0<b) (hr : 0<r)
    (h : a^r ∣ b^r) : a∣b := by
  apply (Nat.factorization_le_iff_dvd ha.ne' hb.ne').mp
  have he := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr h
  rw [Nat.factorization_pow,Nat.factorization_pow] at he
  intro p
  have hv := he p
  simp only [Finsupp.smul_apply,smul_eq_mul] at hv
  exact Nat.le_of_mul_le_mul_left hv hr

theorem tripleJump103 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
        3*(x+i).factorization p < (y+i).factorization p := by
  by_contra hn
  apply noCube103 hx hxy
  intro i hi
  by_contra h
  obtain ⟨p,hp,hd,hj⟩ := witness103 (by omega : 0<y+i) (by omega : 0<x+i)
    (show ¬(y+i)^1 ∣ (x+i)^3 by simpa)
  rw [one_mul] at hj
  exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr hd,hj⟩

theorem rightFree103 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r)
    (hc : x+1 ∣ y+1) (hl : (x+2)^n ∣ (y+2)^r) (hu : (y+2)^r ∣ (x+2)^(n+3)) :
    False := by
  have ht := ((rightLoss103 hx hxy hs hr hl).2 hu).1
  rw [loss103,Nat.gcd_eq_left hc,Nat.div_self (by omega)] at ht
  omega

theorem noBand103 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : 0<r)
    (hl : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r)
    (hu : ∀ i : ℕ, i≤2 → (y+i)^r ∣ (x+i)^(n+3)) : False := by
  rcases le_or_gt r n with h|h
  · have hc : x+1∣y+1 := unpower103 (by omega) (by omega) hr
      ((pow_dvd_pow _ h).trans (hl 1 (by decide)))
    exact rightFree103 hx hxy hs hr hc (hl 2 (by decide)) (hu 2 (by decide))
  apply noCube103 hx hxy
  intro i hi
  apply unpower103 (by omega) (by positivity) hr
  rw [←pow_mul]
  exact (hu i hi).trans (pow_dvd_pow _ (by omega))


theorem outside103 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (n : ℕ) {r : ℕ} (hr : 0<r) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      (r*(y+i).factorization p < n*(x+i).factorization p ∨
       (n+3)*(x+i).factorization p < r*(y+i).factorization p) := by
  by_contra hn
  apply noBand103 (n:=n) hx hxy hs hr
  · intro i hi
    by_contra h
    obtain ⟨p,hp,hd,hj⟩ := witness103 (by omega) (by omega) h
    exact hn ⟨i,p,hi,hp,hd,Or.inl hj⟩
  intro i hi
  by_contra h
  obtain ⟨p,hp,hd,hj⟩ := witness103 (by omega) (by omega) h
  exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr hd,Or.inr hj⟩

/-- Only the upper support is tested. For primes missing there the
lower multiplicities are unrestricted. -/
theorem bandEscape103 {x y n r m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hr : 0<r)
    (h : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i →
      n*(x+i).factorization p ≤ r*(y+i).factorization p ∧
      r*(y+i).factorization p ≤ (n+3)*(x+i).factorization p) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  by_contra hn
  have hd : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  have hs := matchOfNoEscape96 hxy hd hn
  obtain ⟨i,p,hi,hp,hp',hj⟩ := outside103 hx hxy hs n hr
  obtain ⟨ha,hb⟩ := h i hi p hp ((hs i hi p hp).mp hp')
  omega
end Stage103
