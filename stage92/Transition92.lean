import Uniform92
import Center92

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

private theorem scale92 {X Y : ℕ} (ht : 2^72 ≤ Y) (hz : X^27 ≤ Y^10) :
    (7573500*(8*Y^3+4*X^9))^90 ≤ 37867500^90 * Y^300 := by
  let M := max (8*Y^3) (X^9)
  have hM : M^3 ≤ Y^10 := by
    rcases le_total (8*Y^3) (X^9) with h|h
    · unfold M
      rw [max_eq_right h,←pow_mul]
      exact hz
    unfold M
    rw [max_eq_left h,mul_pow,←pow_mul]
    exact (Nat.mul_le_mul_right (Y^(3*3)) (by omega : 8^3 ≤ Y)).trans
      (by rw [mul_comm Y]; exact (pow_succ Y 9).ge)
  have h1 : 8*Y^3 ≤ M := le_max_left _ _
  have h2 : X^9 ≤ M := le_max_right _ _
  calc
    _ ≤ (37867500*M)^90 := Nat.pow_le_pow_left (by omega) _
    _ = 37867500^90 * (M^3)^30 := by rw [mul_pow,←pow_mul]
    _ ≤ 37867500^90 * (Y^10)^30 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)
    _ = _ := by rw [←pow_mul]

/-- At height Y^10 ≥ X^27 the critical ratio must be exceeded, even
    if there are at most 27 distinct primes. -/
theorem transition92 {x y : ℕ} (hx : 4 ≤ x+1) (hxy : x < y)
    (hz : (x+1)^27 ≤ (y+1)^10) (ht : 2^72 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      90*(x+i).factorization p < 17*(y+i).factorization p := by
  by_contra hn
  have H (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) :
      17*(y+i).factorization p ≤ 90*(x+i).factorization p := by
    by_contra! h
    have d := Nat.dvd_of_factorization_pos (show (y+i).factorization p ≠ 0 by omega)
    exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr d,h⟩
  have hy : (x+1)^2 ≤ y+1 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (Nat.succ_pos x) (by decide : 2*10 ≤ 27)).trans hz
  have hU := uniform92 hx hxy hy (hs 0 (by decide) 2 Nat.prime_two).mpr
  have hG : (y+1)^17 ≤ ((x+1).gcd (y+1))^90 :=
    Nat.le_of_dvd (pow_pos (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos x)) _)
      (centerDvd92 (Nat.succ_pos x) (Nat.succ_pos y) (by decide) (H 1 (by decide)))
  have hE : (excess90 x y)^90 ≤ (y+1)^15 := by
    have hv := convex91 (a:=90) (b:=17) (by omega) hxy (by decide) H
    exact hv.trans ((Nat.pow_le_pow_left (show y*(y+1)*(y+2) ≤ (y+1)^3 by nlinarith) 5).trans
      (by rw [←pow_mul]))
  apply lt_irrefl ((y+1)^377)
  calc
    (y+1)^377 = ((y+1)^4)^90*(y+1)^17 := by rw [←pow_mul,←pow_add]
    _ ≤ ((y+1)^4*(x+1).gcd (y+1))^90 := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hG
    _ < (7573500*(8*(y+1)^3+4*(x+1)^9)*(excess90 x y)^3)^90 :=
      Nat.pow_lt_pow_left hU (by decide)
    _ ≤ (37867500^90*(y+1)^300)*((y+1)^15)^3 := by
      rw [mul_pow,←pow_mul,show 3*90=90*3 by decide,pow_mul (excess90 x y) 90 3]
      exact Nat.mul_le_mul (scale92 ht hz) (Nat.pow_le_pow_left hE 3)
    _ ≤ ((y+1)^32*(y+1)^300)*((y+1)^15)^3 := by
      have hh := (show (37867500:ℕ)^90 ≤ (2^72)^32 by decide +kernel).trans
        (Nat.pow_le_pow_left ht 32)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)
    _ = (y+1)^377 := by rw [←pow_mul,←pow_add,←pow_add]

end Stage92
#print axioms Stage92.transition92
