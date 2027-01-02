import Mathlib.Tactic
namespace JointMask850

theorem single_zpow_mask {G : Type*} [CommGroup G] (p : G) (r k L : ℤ) :
    p^(r+L*k) = p^r*(p^k)^L := by
  rw [zpow_add, ← zpow_mul]
  congr 1
  ring

theorem product_mask {G ι : Type*} [CommGroup G] (s : Finset ι)
    (p : ι → G) (r k : ι → ℤ) (L : ℤ) :
    (∏ i ∈ s, p i^(r i+L*k i)) =
    (∏ i ∈ s, p i^(r i))*(∏ i ∈ s, p i^(k i))^L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [ih, single_zpow_mask, mul_zpow]
    simp only [mul_assoc, mul_left_comm, mul_comm]

theorem cleared_power_coset {R : Type*} [CommRing R] (a b c d w : R)
    (k : ℕ) (hb : b*w=1) (h : a*b^k=c*d^k) : a=c*(d*w)^k := by
  calc
    a = a*(b*w)^k := by rw [hb, one_pow, mul_one]
    _ = (a*b^k)*w^k := by rw [mul_pow]; ring
    _ = (c*d^k)*w^k := by rw [h]
    _ = c*(d*w)^k := by rw [mul_pow]; ring

theorem nested_projection {l x y : ℤ} {k h : ℕ} (hk : k≤h)
    (hh : l^h ∣ x-y) : l^k ∣ x-y :=
  dvd_trans (pow_dvd_pow _ hk) hh

theorem mask_coupling {α : Type*} (A B C : α → Prop) (x : α)
    (ha : A x) (hb : B x) (hc : C x) :
    ∃ z, A z ∧ B z ∧ C z := ⟨x,ha,hb,hc⟩

#print axioms single_zpow_mask
#print axioms product_mask
#print axioms cleared_power_coset
#print axioms nested_projection
#print axioms mask_coupling
end JointMask850
