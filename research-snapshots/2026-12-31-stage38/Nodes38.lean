import Moment38
namespace Cubic850.N38
open Finset Polynomial
noncomputable section

def row (m n r : ℕ) : Finset ℕ := (range (n+1)).image (fun j => m*j+r)
def nodes (m n : ℕ) : Finset ℕ := row m n 0 ∪ row m n 1

theorem rowInj {m r : ℕ} (hm : 0<m) :
    Function.Injective (fun j : ℕ => m*j+r) := by
  intro i j h
  change m*i+r=m*j+r at h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)

theorem rowDisjoint {m n : ℕ} (hm : 2≤m) :
    Disjoint (row m n 0) (row m n 1) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨i,hi,he⟩ := mem_image.mp ha
  obtain ⟨j,hj,hf⟩ := mem_image.mp hb
  have H : (m*i+0)%m=(m*j+1)%m := congrArg (fun z : ℕ => z%m) (he.trans hf.symm)
  simp [Nat.add_mod, Nat.mod_eq_of_lt (show 1<m by omega), Nat.mul_mod_right] at H

theorem cardNodes {m n : ℕ} (hm : 2≤m) : (nodes m n).card=2*n+2 := by
  rw [nodes,card_union_of_disjoint (rowDisjoint hm),row,row,
    card_image_of_injective _ (rowInj (by omega : 0<m)),
    card_image_of_injective _ (rowInj (by omega : 0<m)),card_range]
  omega

/-- Two rows of the sparse Padé polynomial, in the variable T^m. -/
def leftPoly (m n : ℕ) : ℚ[X] :=
  ∑ j ∈ range (n+1), C (weight (nodes m n) (m*j)) * X^j

def rightPoly (m n : ℕ) : ℚ[X] :=
  ∑ j ∈ range (n+1), C (-weight (nodes m n) (m*j+1)) * X^j

theorem sparseSplit {m n : ℕ} (hm : 2≤m) :
    sparse (nodes m n) = (leftPoly m n).comp (X^m) - X*(rightPoly m n).comp (X^m) := by
  have H : sparse (nodes m n) =
      (∑ j ∈ range (n+1), C (weight (nodes m n) (m*j)) * X^(m*j)) +
      (∑ j ∈ range (n+1), C (weight (nodes m n) (m*j+1)) * X^(m*j+1)) := by
    unfold sparse
    rw [show nodes m n = row m n 0 ∪ row m n 1 from rfl,sum_union (rowDisjoint hm)]
    unfold row
    rw [sum_image (rowInj (by omega : 0<m)).injOn,
      sum_image (rowInj (by omega : 0<m)).injOn]
    simp
  rw [H]
  unfold leftPoly rightPoly
  simp only [Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,← pow_mul,
    map_neg,neg_comp,neg_mul,sum_neg_distrib,mul_neg,neg_neg,sub_eq_add_neg,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [pow_succ]
  ring

theorem sparsePadéOrder {m n : ℕ} (hm : 2≤m) :
    (X-1)^(2*n+1) ∣ (leftPoly m n).comp (X^m)-X*(rightPoly m n).comp (X^m) := by
  have H := sparseMultiplicity (nodes m n)
  rw [cardNodes hm,sparseSplit hm,show 2*n+2-1=2*n+1 by omega] at H
  exact H

theorem sparsePadéExact {m n : ℕ} (hm : 2≤m) :
    ¬ (X-1)^(2*n+2) ∣ (leftPoly m n).comp (X^m)-X*(rightPoly m n).comp (X^m) := by
  have H := sparseNotHigher (nodes m n) (by rw [cardNodes hm];omega)
  rw [cardNodes hm,sparseSplit hm] at H
  exact H

end
end Cubic850.N38
#print axioms Cubic850.N38.sparsePadéOrder
#print axioms Cubic850.N38.sparsePadéExact
