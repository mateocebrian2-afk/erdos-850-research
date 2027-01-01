import Mathlib.Data.Finset.Card

/-! Pigeonhole approximation with strict error, allowing a zero quotient. -/
namespace Stage99

theorem approx99 {A B N : ℕ} (ha : 0<A) (hn : 0<N) :
    ∃ r s e : ℕ, 0<r ∧ r≤N ∧ N*e<A ∧ r*B≤s*A+e ∧ s*A≤r*B+e := by
  let t (j : ℕ) := (j*B)%A
  let f (j : ℕ) := (N*t j)/A
  have hc : (Finset.range N).card < (Finset.range (N+1)).card := by
    simp only [Finset.card_range]; omega
  have hf : Set.MapsTo f (Finset.range (N+1)) (Finset.range N) := by
    intro j _
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ha).mpr
      (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt (j*B) ha) hn))
  obtain ⟨i,hi,j,hj,hij,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  obtain ⟨i,j,hij,hj,he⟩ : ∃ i j : ℕ, i<j ∧ j≤N ∧ f i=f j := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,Nat.le_of_lt_succ (Finset.mem_range.mp hj),he⟩
    exact ⟨j,i,h,Nat.le_of_lt_succ (Finset.mem_range.mp hi),he.symm⟩
  have he' : N*t j < N*t i + A ∧ N*t i < N*t j + A := by
    have hu (k : ℕ) : A*f k + (N*t k)%A = N*t k := Nat.div_add_mod _ _
    have hi := hu i
    rw [he] at hi
    have := hu j
    have := Nat.mod_lt (N*t i) ha
    have := Nat.mod_lt (N*t j) ha
    omega
  let q (j : ℕ) := j*B/A
  have hq : q i≤q j := Nat.div_le_div_right (Nat.mul_le_mul_right B hij.le)
  have heq : (j-i)*B + t i = (q j-q i)*A + t j := by
    have ht (k : ℕ) : q k*A+t k=k*B := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have := ht i
    have := ht j
    rw [Nat.sub_mul,Nat.sub_mul]
    have := Nat.mul_le_mul_right A hq
    have := Nat.mul_le_mul_right B hij.le
    omega
  rcases le_total (t i) (t j) with h|h
  · exact ⟨j-i,q j-q i,t j-t i,by omega,by omega,
      by rw [Nat.mul_sub]; omega,by omega,by omega⟩
  exact ⟨j-i,q j-q i,t i-t j,by omega,by omega,
    by rw [Nat.mul_sub]; omega,by omega,by omega⟩

end Stage99
