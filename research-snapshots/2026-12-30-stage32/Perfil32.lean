import Region31
namespace Cubic850.N32
open Finset Matrix
def sizes (n : ℕ) (k : Fin 7) : ℕ :=
  (if k.val=0 ∨ k.val=6 then 24 else if k.val=1 ∨ k.val=5 then 93
   else if k.val=2 ∨ k.val=4 then 147 else 172)*n
def heights (n : ℕ) (l : Fin 4) : ℕ :=
  (if l.val=0 ∨ l.val=3 then 158 else 192)*n+6
def shifts (n : ℕ) (l : Fin 4) : ℕ :=
  (if l.val=0 then 5 else if l.val=1 then 0 else if l.val=2 then 14 else 43)*n
abbrev Index7 (n : ℕ) := N27.Ix (N:=700*n) (S:=sizes n)
abbrev Id7 (n : ℕ) := Fin (700*n)

theorem sizesSum (n : ℕ) : ∑ k,sizes n k = 700*n := by
  norm_num [Fin.sum_univ_succ,sizes]
  omega

theorem sizesSq (n : ℕ) : ∑ k,(sizes n k:ℝ)^2 = 91252*(n:ℝ)^2 := by
  norm_num [Fin.sum_univ_succ,sizes]
  ring

theorem sizesPos {n : ℕ} (hn : 0 < n) (k : Fin 7) : 0 < sizes n k := by
  unfold sizes
  split_ifs <;> positivity

theorem sizesLimit (n : ℕ) (k : Fin 7) : sizes n k ≤ 172*n := by
  unfold sizes
  split_ifs <;> omega

theorem heightsCard {n : ℕ} (hn : 0 < n) :
    (∀ l,7 ≤ heights n l) ∧ (∑ k,sizes n k) ≤ ∑ l,(heights n l-7+1) := by
  constructor
  · intro l
    unfold heights
    split_ifs <;> omega
  · rw [sizesSum]
    norm_num [Fin.sum_univ_succ,heights]
    omega

theorem index7 (n : ℕ) : Nonempty (Index7 n) := by
  classical
  apply Fintype.card_eq.mp
  rw [Fintype.card_fin,Fintype.card_sigma]
  simp only [Fintype.card_fin,sizesSum]

end Cubic850.N32
#print axioms Cubic850.N32.heightsCard
