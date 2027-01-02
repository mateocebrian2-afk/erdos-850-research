import Mathlib.Tactic
namespace SaturatedOrder850

theorem pivot_cancel {l x : ℤ} (hl : l ≠ 0) (v : ℕ)
    (h : l^(v+1) ∣ l^v*x) : l ∣ x := by
  rcases h with ⟨k,hk⟩
  rw [pow_succ] at hk
  have hp : l^v ≠ 0 := pow_ne_zero _ hl
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ hp
  calc
    l^v*x = (l^v*l)*k := hk
    _ = l^v*(l*k) := by ring

theorem scaled_pivot {l x : ℤ} (hl : l ≠ 0) {H v : ℕ}
    (hv : v < H) (h : l^H ∣ l^v*x) : l ∣ x := by
  apply pivot_cancel hl v
  exact dvd_trans (pow_dvd_pow _ (by omega)) h

theorem row_subtraction {l x y : ℤ}
    (h1 : l^2 ∣ x+y) (h2 : l^2 ∣ x+(1+l)*y) :
    l^2 ∣ l*y := by
  convert dvd_sub h2 h1 using 1 <;> ring

theorem lifted_rank_two_example {l x y : ℤ} (hl : l ≠ 0)
    (h1 : l^2 ∣ x+y) (h2 : l^2 ∣ x+(1+l)*y) :
    l ∣ x ∧ l ∣ y := by
  have hy : l ∣ y := by
    apply pivot_cancel hl 1
    simpa using row_subtraction h1 h2
  have hh : l^1 ∣ l^2 := pow_dvd_pow _ (by norm_num)
  have hxy : l ∣ x+y := by simpa using dvd_trans hh h1
  exact ⟨by simpa using dvd_sub hxy hy,hy⟩

theorem linear_certificate {m a b c d x y : ℤ}
    (h1 : m ∣ a*x+b*y) (h2 : m ∣ c*x+d*y) (u v : ℤ) :
    m ∣ (u*a+v*c)*x+(u*b+v*d)*y := by
  convert dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v) using 1 <;> ring

theorem certificate_first {l a b c d x y u v : ℤ} (hl : l ≠ 0)
    (h1 : l^2 ∣ a*x+b*y) (h2 : l^2 ∣ c*x+d*y)
    (ha : l^2 ∣ u*a+v*c-l) (hb : l^2 ∣ u*b+v*d) : l ∣ x := by
  have hh := linear_certificate h1 h2 u v
  have he : l^2 ∣ (u*a+v*c-l)*x+(u*b+v*d)*y :=
    dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  have hc : l^2 ∣ l*x := by convert dvd_sub hh he using 1 <;> ring
  apply pivot_cancel hl 1
  simpa using hc

#print axioms pivot_cancel
#print axioms scaled_pivot
#print axioms row_subtraction
#print axioms lifted_rank_two_example
#print axioms linear_certificate
#print axioms certificate_first
end SaturatedOrder850
