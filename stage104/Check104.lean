import Local103

/-! Small exact remainder check for two tenth powers at distance one or two.
Kernel reduction uses only natural arithmetic. -/
namespace Stage104
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

private def rem104 (m b k : ℕ) : Bool :=
  let z := k*m^10
  let a := b^10
  (z+1)%a != 0 && (z+2)%a != 0 && (z-1)%a != 0 && (z-2)%a != 0

def check104 (m : ℕ) : Bool :=
  (List.range (m+1)).all fun b =>
    b < 2 || (List.range (756*b^5/m^7)).all fun j => rem104 m b (j+1)

theorem table104 : (List.range 28).all check104 = true := by decide +kernel

theorem twoTenth104 {m b k z : ℕ} (hm : m≤27) (hb : 2≤b) (hbm : b≤m)
    (hk : 0<k) (hh : k*m^7≤756*b^5) (hz : b^10∣z)
    (hd : z≠k*m^10) (hl : z≤k*m^10+2) (hu : k*m^10≤z+2) : False := by
  have ht := List.all_eq_true.mp table104 m (List.mem_range.mpr (by omega))
  unfold check104 at ht
  have hr := List.all_eq_true.mp ht b (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true] at hr
  have h := hr.resolve_left (by simp [show ¬b<2 by omega])
  have hk' : k≤756*b^5/m^7 := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0<m))).mpr hh
  have hv := List.all_eq_true.mp h (k-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hk] at hv
  simp only [rem104, Bool.and_eq_true, bne_iff_ne] at hv
  have hp := Nat.mod_eq_zero_of_dvd hz
  rcases (show z=k*m^10+1 ∨ z=k*m^10+2 ∨ z=k*m^10-1 ∨ z=k*m^10-2 by omega) with e|e|e|e <;>
    rw [e] at hp <;> tauto
end Stage104
