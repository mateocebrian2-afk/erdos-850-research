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

-- The uniqueness hypothesis is the external binomial Thue theorem for
-- a specified nonexceptional coefficient pair with an existing (1,1) witness.
theorem unique_small_thue_gap {A B x y delta : ℤ}
    (hu : ∀ u v : ℤ, 0<u → 0<v → |B*v^3-A*u^3|≤3 → u=1 ∧ v=1)
    (hx : 0<x) (hy : 0<y) (hd : |delta|≤3)
    (he : B*y^3-A*x^3=delta) : B-A=delta := by
  have hs : |B*y^3-A*x^3|≤3 := by rw [he]; exact hd
  obtain ⟨hxx,hyy⟩ := hu x y hx hy hs
  simpa [hxx,hyy] using he

theorem cubic_witness_wrong_gap : ¬ ((2:ℤ)-3=2) := by norm_num

#print axioms unique_small_thue_gap
#print axioms cubic_witness_wrong_gap
#print axioms single_zpow_mask
#print axioms product_mask
#print axioms cleared_power_coset
#print axioms nested_projection
#print axioms mask_coupling
end JointMask850
