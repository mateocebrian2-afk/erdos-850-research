import Abc95
import Criterion95

namespace Stage95

theorem upperInclusion95 {x y : ℕ} (hxy : x<y) :
    (∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → p∣x+i) ↔ upperRad95 y ∣ y-x := by
  refine ⟨fun h => (radicalGap95 hxy h).1, ?_⟩
  intro h i hi p hp hu
  have hb : p ∣ y*(y+1)*(y+2) := by
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu _) _
    exact dvd_mul_of_dvd_right hu _
  have hy : 0<y := Nat.zero_lt_of_lt hxy
  have hr : p ∣ upperRad95 y :=
    Finset.dvd_prod_of_mem (fun q : ℕ => q) (Nat.mem_primeFactors.mpr ⟨hp,hb,by positivity⟩)
  apply (Nat.dvd_add_left (hr.trans h)).mp
  rwa [show x+i+(y-x)=y+i by omega]

/-- At fixed y, the reverse inclusion alone is exactly the small radical problem. -/
theorem reverseExists95 {y : ℕ} (hy : 0<y) :
    (∃ x : ℕ, 0<x ∧ x<y ∧
      ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → p∣x+i) ↔ upperRad95 y < y := by
  constructor
  · rintro ⟨x,hx,hxy,h⟩
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) ((upperInclusion95 hxy).mp h)).trans_lt (by omega)
  intro h
  have hp : 0<upperRad95 y := Nat.pos_of_dvd_of_pos
    (Nat.prod_primeFactors_dvd (y*(y+1)*(y+2))) (by positivity)
  have hl : y-upperRad95 y<y := by omega
  refine ⟨_,Nat.sub_pos_of_lt h,hl,(upperInclusion95 hl).mpr ?_⟩
  rw [Nat.sub_sub_self h.le]

/-- The gap must follow the radical progression. On that progression,
    testing only the product of the three denominators is sufficient. -/
theorem radicalTest95 {x y : ℕ} (hx : 0<x) (hxy : x<y) :
    (∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) ↔
    (upperRad95 y ∣ y-x ∧ tail95 x y 1 ∣ (y-x)^(Nat.log 2 (tail95 x y 1))) := by
  rw [← upperInclusion95 hxy,← oneSide95 hx (Nat.sub_pos_of_lt hxy)
      (Or.inl (show x+(y-x)=y by omega))]
  constructor
  · intro hs
    exact ⟨fun i hi p hp => (hs i hi p hp).mpr,fun i hi p hp => (hs i hi p hp).mp⟩
  rintro ⟨h₁,h₂⟩ i hi p hp
  exact ⟨h₂ i hi p hp,h₁ i hi p hp⟩

end Stage95
