import Mathlib.Tactic
namespace RelativePrimary850

theorem difference_four {x y : ℤ} (h : 4 ∣ x+3*y) : 4 ∣ x-y := by
  rcases h with ⟨k,hk⟩
  exact ⟨k-y,by linarith⟩

theorem difference_five {x y : ℤ} (h : 5 ∣ 4*x+y) : 5 ∣ x-y := by
  rcases h with ⟨k,hk⟩
  exact ⟨x-k,by linarith⟩

theorem center_even {x y : ℤ} (h : 4 ∣ x-y) (hy : 2 ∣ y) :
    2 ∣ x ∧ 2 ∣ y := by
  rcases h with ⟨k,hk⟩
  obtain ⟨j,hj⟩ := hy
  exact ⟨⟨2*k+j,by linarith⟩,⟨j,hj⟩⟩

theorem gcd_powers {G : Type*} [CommGroup G] (x : G)
    (h25 : x^25=1) (h20 : x^20=1) : x^5=1 := by
  calc
    x^5 = x^5*1 := by simp
    _ = x^5*x^20 := by rw [h20]
    _ = x^25 := by rw [←pow_add]
    _ = 1 := h25

theorem lattice_both_powers {r z : ℤ} {a b : ℕ}
    (ha : r^a ∣ z) (hb : r^b ∣ z) : r^(max a b) ∣ z := by
  rcases le_total a b with h | h
  · simpa [max_eq_right h] using hb
  · simpa [max_eq_left h] using ha

theorem homogeneous_error (d : ℤ) :
    3*(d-1)^2+2*(d-1)^3+1-d^2 = 2*(d-1)*(d^2-d-1) ∧
    2+6*(d-1)+3*(d-1)^2+d^2=4*d^2-1 := by
  constructor <;> ring

theorem concrete_group_values :
    (14207:ℕ)%5=2 ∧ (493710450572033:ℕ)%5=3 ∧
    (14207:ℕ)^2%11=3 ∧ (493710450572033:ℕ)^2%11=4 ∧
    (14207:ℕ)^11%23=1 ∧ (493710450572033:ℕ)^11%23=22 ∧
    ((14207:ℕ)%101)^25%101=10 ∧ ((493710450572033:ℕ)%101)^25%101=91 ∧
    ((14207:ℕ)%101)^20%101=95 ∧ ((493710450572033:ℕ)%101)^20%101=84 ∧
    (10:ℕ)^4%101=1 ∧ 10*91%101=1 ∧ (95:ℕ)^5%101=1 ∧ 95*84%101=1 ∧
    ((7014144371276872831:ℕ)%101)^5%101=1 ∧
    (86*17*19*24*90:ℕ)%101=16 ∧ (16:ℕ)^50%101=1 := by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_common_101 : ∀ m : Fin 101,
    ¬ (m.val^5%101=1 ∧ (((m.val+100)%101)^50)%101=1) := by
  decide

#print axioms difference_four
#print axioms difference_five
#print axioms center_even
#print axioms gcd_powers
#print axioms lattice_both_powers
#print axioms homogeneous_error
#print axioms concrete_group_values
#print axioms no_common_101
end RelativePrimary850
