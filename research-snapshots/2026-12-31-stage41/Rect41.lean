import Nodes38
namespace Erdos850.N41
open Finset Polynomial Cubic850.N38
noncomputable section

def rectNodes (m a b : ℕ) : Finset ℕ := row m a 0 ∪ row m b 1
theorem rectDisjoint {m a b : ℕ} (hm : 2≤m) :
    Disjoint (row m a 0) (row m b 1) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨i,hi,he⟩ := mem_image.mp ha
  obtain ⟨j,hj,hf⟩ := mem_image.mp hb
  have H : (m*i+0)%m=(m*j+1)%m := congrArg (fun z : ℕ => z%m) (he.trans hf.symm)
  simp [Nat.add_mod, Nat.mod_eq_of_lt (show 1<m by omega), Nat.mul_mod_right] at H

theorem cardRect {m a b : ℕ} (hm : 2≤m) : (rectNodes m a b).card=a+b+2 := by
  rw [rectNodes,card_union_of_disjoint (rectDisjoint hm),row,row,
    card_image_of_injective _ (rowInj (by omega : 0<m)),
    card_image_of_injective _ (rowInj (by omega : 0<m)),card_range,card_range]
  omega

/-- Two rows of the sparse Padé polynomial, in the variable T^m. -/
def rectLeft (m a b : ℕ) : ℚ[X] :=
  ∑ j ∈ range (a+1), C (weight (rectNodes m a b) (m*j)) * X^j

def rectRight (m a b : ℕ) : ℚ[X] :=
  ∑ j ∈ range (b+1), C (-weight (rectNodes m a b) (m*j+1)) * X^j

theorem rectSplit {m a b : ℕ} (hm : 2≤m) :
    sparse (rectNodes m a b) = (rectLeft m a b).comp (X^m) - X*(rectRight m a b).comp (X^m) := by
  have H : sparse (rectNodes m a b) =
      (∑ j ∈ range (a+1), C (weight (rectNodes m a b) (m*j)) * X^(m*j)) +
      (∑ j ∈ range (b+1), C (weight (rectNodes m a b) (m*j+1)) * X^(m*j+1)) := by
    unfold sparse
    rw [show rectNodes m a b = row m a 0 ∪ row m b 1 from rfl,sum_union (rectDisjoint hm)]
    unfold row
    rw [sum_image (rowInj (by omega : 0<m)).injOn,
      sum_image (rowInj (by omega : 0<m)).injOn]
    simp
  rw [H]
  unfold rectLeft rectRight
  simp only [Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,← pow_mul,
    map_neg,neg_comp,neg_mul,sum_neg_distrib,mul_neg,neg_neg,sub_eq_add_neg,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [pow_succ]
  ring

theorem rectOrder {m a b : ℕ} (hm : 2≤m) :
    (X-1)^(a+b+1) ∣ (rectLeft m a b).comp (X^m)-X*(rectRight m a b).comp (X^m) := by
  have H := sparseMultiplicity (rectNodes m a b)
  rw [cardRect hm,rectSplit hm,show a+b+2-1=a+b+1 by omega] at H
  exact H

theorem rectExact {m a b : ℕ} (hm : 2≤m) :
    ¬ (X-1)^(a+b+2) ∣ (rectLeft m a b).comp (X^m)-X*(rectRight m a b).comp (X^m) := by
  have H := sparseNotHigher (rectNodes m a b) (by rw [cardRect hm];omega)
  rw [cardRect hm,rectSplit hm] at H
  exact H

end
end Erdos850.N41
#print axioms Erdos850.N41.rectOrder
#print axioms Erdos850.N41.rectExact
