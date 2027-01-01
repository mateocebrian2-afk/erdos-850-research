import Exact95
import Collapse95
import Either95
import JoinPair95
import Strip95

/-! Three-variable statements in the reduced denominator D, the reduced
    numerator N and the difference. D and N need not be coprime. -/
namespace Stage95
set_option maxHeartbeats 1500000

theorem flipMass95 (x y : ℕ) : mass95 y x = mass95 x y := by
  unfold mass95
  rw [Nat.gcd_comm y x, Nat.gcd_comm (y+1), Nat.gcd_comm (y+2)]

/-- Exact denominator identity. The two gcds must be taken separately. -/
theorem balance95 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hp : 2∣x ↔ 2∣y) :
    tail95 x y 1 * quiet95 x y * Nat.gcd (tail95 x y 1) (y-x) *
      Nat.gcd (tail95 y x 1) (y-x) = block95 x := by
  have hy := hx.trans hxy
  have hg : 0 < mass95 x y := by
    unfold mass95
    exact Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx)
      (Nat.gcd_pos_of_pos_left _ (by omega))) (Nat.gcd_pos_of_pos_left _ (by omega))
  have hd := collapse95 (δ:=y-x) hx hy (Or.inl (by omega)) hp 1
  have hn := collapse95 (δ:=y-x) hy hx (Or.inr (by omega)) hp.symm 1
  rw [pow_one] at hd hn
  have he := exactGap95 hx hy
  rw [←splitGap95 x y,←splitGap95 y x,flipMass95 x y,←hd,←hn] at he
  have hm : quiet95 x y * Nat.gcd (tail95 x y 1) (y-x) *
      Nat.gcd (tail95 y x 1) (y-x) = mass95 x y := by
    have hu := tailPos95 hx y 2
    have hv := tailPos95 hy x 2
    apply Nat.mul_left_cancel (show 0<mass95 x y^2 * tail95 x y 2 * tail95 y x 2 by positivity)
    convert he using 1 <;> ring
  rw [mul_assoc, mul_assoc,←mul_assoc (quiet95 x y),hm,splitGap95]

/-- A quantitative obstruction independent of any finite check. -/
theorem balanceGrowth95 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hp : 2∣x ↔ 2∣y) :
    (x+1) * (Nat.gcd (tail95 x y 1) (y-x) * Nat.gcd (tail95 y x 1) ((y-x)^4))^3 <
      7573500*(tail95 x y 1 * tail95 y x 1)^3 := by
  have hd := collapse95 (δ:=y-x) hx (hx.trans hxy) (Or.inl (by omega)) hp 1
  have hn := collapse95 (δ:=y-x) (hx.trans hxy) hx (Or.inr (by omega)) hp.symm 4
  rw [pow_one] at hd
  have hu := Nat.gcd_pos_of_pos_left (y-x) (tailPos95 hx y 1)
  have hv := Nat.gcd_pos_of_pos_left ((y-x)^4) (tailPos95 (hx.trans hxy) x 1)
  have h : x+1 < 7573500*(tail95 x y 2 * tail95 y x 5)^3 := globalReverse95 hx hxy hp.mpr
  apply (Nat.mul_lt_mul_of_pos_right h (by positivity :
    0 < (Nat.gcd (tail95 x y 1) (y-x) * Nat.gcd (tail95 y x 1) ((y-x)^4))^3)).trans_eq
  rw [mul_assoc,←mul_pow,mul_mul_mul_comm,hd,hn]

/-- The gap cannot absorb both products at the indicated powers. -/
theorem incompatible95 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ¬ (tail95 x y 1 ∣ y-x ∧ tail95 y x 1 ∣ (y-x)^4) := by
  rintro ⟨hd,hn⟩
  have hp : 2∣x ↔ 2∣y := hs 0 (by decide) 2 Nat.prime_two
  have hu := collapse95 (δ:=y-x) hx (hx.trans hxy) (Or.inl (by omega)) hp 1
  have hv := collapse95 (δ:=y-x) (hx.trans hxy) hx (Or.inr (by omega)) hp.symm 4
  rw [pow_one,Nat.gcd_eq_left hd] at hu
  rw [Nat.gcd_eq_left hn] at hv
  have u : tail95 x y 2 = 1 := Nat.mul_right_cancel (tailPos95 hx y 1) (hu.trans (one_mul _).symm)
  have v : tail95 y x 5 = 1 := Nat.mul_right_cancel (tailPos95 (hx.trans hxy) x 1) (hv.trans (one_mul _).symm)
  have hc (i : ℕ) (hi : i≤2) : y+i ∣ (x+i)^5 := by
    have hi' : part95 (y+i) (x+i) 5 ∣ tail95 y x 5 := by
      unfold tail95
      rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_left _ _
    rw [v] at hi'
    simpa only [one_mul] using partDiv95 hi'
  have h : 4 ≤ tail95 x y 2 := (belowFive95 hx hxy hs hc).2.2
  omega

end Stage95
