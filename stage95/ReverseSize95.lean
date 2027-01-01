import ReverseForm95

namespace Stage95
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

/-- Bounds for the polygon i+j ≤ 12, i+2j ≤ 16. -/
private theorem weight {x y : ℤ} (hx : 64 ≤ x) (hxy : x ≤ y) (hy : y ≤ x^2)
    (i j : ℕ) (h1 : i+j ≤ 12) (h2 : i+2*j ≤ 16) :
    x^i*y^j ≤ x^8*y^4 := by
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  by_cases hj : j≤4
  · have hi : i ≤ 8+(4-j) := by omega
    calc
      _ ≤ x^(8+(4-j))*y^j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by omega : 1≤x) hi) (by positivity)
      _ = x^8*(x^(4-j)*y^j) := by rw [pow_add,mul_assoc]
      _ ≤ x^8*(y^(4-j)*y^j) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le hxy _) (by positivity)) (by positivity)
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel hj]
  · have hi : i + 2*(j-4) ≤ 8 := by omega
    calc
      _ = x^i*(y^(j-4)*y^4) := by rw [←pow_add, Nat.sub_add_cancel (by omega : 4≤j)]
      _ ≤ x^i*((x^2)^(j-4)*y^4) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0.le hy _) (by positivity)) (by positivity)
      _ = x^(i+2*(j-4))*y^4 := by rw [←pow_mul,←mul_assoc, ←pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by omega : 1≤x) hi) (by positivity)

private theorem inner {x y : ℤ} (hx : 64 ≤ x) (hxy : x ≤ y) (hy : y ≤ x^2)
    (i j : ℕ) (h1 : i+j < 12) (h2 : i+2*j < 16) :
    64*(x^i*y^j) ≤ x^8*y^4 := by
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  calc
    _ ≤ x*(x^i*y^j) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = x^(i+1)*y^j := by rw [pow_succ', mul_assoc]
    _ ≤ _ := weight hx hxy hy _ _ (by omega) (by omega)

/-- For X≥64 the positive boundary coefficients sum to 571.
    Positive interior terms each gain an additional factor of 64. -/
theorem reverseUpper95 {x y : ℤ} (hx : 64 ≤ x) (hxy : x ≤ y) (hy : y ≤ x^2) :
    reverseForm95 x y ≤ 700*(y-x)^2*(x^8*y^4) := by
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  unfold reverseForm95
  rw [mul_comm (700:ℤ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold reverseCore95
  linarith only [
    weight hx hxy hy 12 0 (by decide) (by decide),
    show 0 ≤ x^11*y^1 by positivity,
    weight hx hxy hy 10 2 (by decide) (by decide),
    show 0 ≤ x^9*y^3 by positivity,
    show 0 ≤ x^9*y^1 by positivity,
    weight hx hxy hy 8 4 (by decide) (by decide),
    inner hx hxy hy 8 2 (by decide) (by decide),
    inner hx hxy hy 7 3 (by decide) (by decide),
    inner hx hxy hy 7 1 (by decide) (by decide),
    show 0 ≤ x^6*y^4 by positivity,
    show 0 ≤ x^6*y^2 by positivity,
    show 0 ≤ x^5*y^5 by positivity,
    inner hx hxy hy 5 3 (by decide) (by decide),
    weight hx hxy hy 4 6 (by decide) (by decide),
    show 0 ≤ x^4*y^4 by positivity,
    show 0 ≤ x^4*y^2 by positivity,
    show 0 ≤ x^3*y^5 by positivity,
    inner hx hxy hy 3 3 (by decide) (by decide),
    inner hx hxy hy 2 6 (by decide) (by decide),
    show 0 ≤ x^2*y^4 by positivity,
    inner hx hxy hy 2 2 (by decide) (by decide),
    show 0 ≤ x^1*y^7 by positivity,
    inner hx hxy hy 1 5 (by decide) (by decide),
    weight hx hxy hy 0 8 (by decide) (by decide),
    show 0 ≤ x^0*y^6 by positivity,
    show 0 ≤ x^8*y^4 by positivity]

end Stage95
