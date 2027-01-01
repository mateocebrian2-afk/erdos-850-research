import Std

namespace Stage83

/-- A candidate index in G for each residue. For duplicate entries the
    last index is retained. The candidate itself is checked by covers83. -/
private def reverseIndex83 (l : Nat) (G : Array Nat) : Array Nat := Id.run do
  let mut idx := Array.replicate l 0
  for j in [:G.size] do
    idx := idx.setIfInBounds (G[j]?.getD 0) j
  return idx

/-- Verify coverage of every sixth power of a nonzero representative.
    Checking the index and its value makes the soundness proof independent
    of the implementation of the reverse index. -/
def covers83 (l : Nat) (G : Array Nat) : Bool :=
  let idx := reverseIndex83 l G
  (List.range l).all fun y =>
    let z := y^6 % l
    let j := idx[z]?.getD 0
    y == 0 || (decide (j < G.size) && G[j]?.getD 0 == z)

theorem coverage83 {l : Nat} {G : Array Nat} (hc : covers83 l G = true)
    (y : Nat) (hy : y<l) (hy0 : y≠0) :
    ∃ j : Nat, j < G.size ∧ G[j]?.getD 0 = y^6%l := by
  unfold covers83 at hc
  have H := List.all_eq_true.mp hc y (List.mem_range.mpr hy)
  refine ⟨(reverseIndex83 l G)[y^6%l]?.getD 0, ?_⟩
  simpa [hy0] using H

end Stage83

#print axioms Stage83.coverage83
