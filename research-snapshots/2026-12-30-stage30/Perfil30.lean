import Tabla30
namespace Cubic850.N30
open Finset Matrix
def sizes (n : ℕ) (k : Fin 7) : ℕ :=
  (if k.val=0 ∨ k.val=6 then 23 else if k.val=1 ∨ k.val=5 then 93
   else if k.val=2 ∨ k.val=4 then 149 else 170)*n
def heights (n : ℕ) (l : Fin 4) : ℕ :=
  (if l.val=0 ∨ l.val=3 then 161 else 189)*n+6
def shifts (n : ℕ) (l : Fin 4) : ℕ :=
  (if l.val=0 then 3 else if l.val=1 then 0 else if l.val=2 then 14 else 39)*n
abbrev Index7 (n : ℕ) := N27.Ix (N:=700*n) (S:=sizes n)
abbrev Id7 (n : ℕ) := Fin (700*n)

theorem sizesSum (n : ℕ) : ∑ k,sizes n k = 700*n := by
  norm_num [Fin.sum_univ_succ,sizes]
  omega

theorem sizesSq (n : ℕ) : ∑ k,(sizes n k:ℝ)^2 = 91658*(n:ℝ)^2 := by
  norm_num [Fin.sum_univ_succ,sizes]
  ring

theorem sizesPos {n : ℕ} (hn : 0 < n) (k : Fin 7) : 0 < sizes n k := by
  unfold sizes
  split_ifs <;> positivity

theorem sizesLimit (n : ℕ) (k : Fin 7) : sizes n k ≤ 170*n := by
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

/-- Column-scaling identity for arbitrary profiles. -/
theorem clearDenom {N W t u : ℕ} {S : Fin W → ℕ} {B : ℤ}
    (R : Type) [Field R] [CharZero R] (hB : B ≠ 0)
    (e : N27.Ix (N:=N) (S:=S)) (l m : Fin N → ℕ) :
    ((N27.mat B t u e l m).det : R) = (B:R)^(∑ j,l j*(W-1)) *
     (Matrix.of fun i j : Fin N =>
       ((t*l j+u*m j).choose (e i).2.val : R) *
       ((B:R)⁻¹^(l j)*(-3:R)^(m j))^(e i).1.val).det := by
  rw [Int.cast_det, ← prod_pow_eq_pow_sum, ← Matrix.det_mul_row]
  congr 1
  ext i j : 1
  simp only [map_apply,N27.mat,E24.interp,of_apply,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_natCast,
    Int.cast_ofNat]
  have hB' : (B:R) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hk : (e i).1.val ≤ W-1 := by have := (e i).1.isLt;omega
  rw [mul_pow, ← pow_mul, ← pow_mul,
      inv_pow, Nat.mul_sub, pow_sub₀ _ hB' (Nat.mul_le_mul_left _ hk)]
  ring

/-- Select a nonzero integer minor from a variable-height, shifted grid. -/
theorem variableMinor {N W H t u : ℕ} {S : Fin W → ℕ} {B : ℤ}
    (hB : B ≠ 0) (hc : Nat.Coprime t u) (hh : H ≤ u)
    (hs : ∀ k,0 < S k) (J g : Fin H → ℕ)
    (hj : ∀ l,W ≤ J l) (hcard : ∑ k,S k ≤ ∑ l,(J l-W+1))
    (e : N27.Ix (N:=N) (S:=S)) :
    ∃ (l : Fin N → Fin H) (m : Fin N → ℕ),
      (∀ j,m j < J (l j)) ∧ Function.Injective (fun j => ((l j).val,m j)) ∧
      (N27.mat B t u e (fun j => (l j).val) (fun j => g (l j)+m j)).det ≠ 0 := by
  have hi := Interp20.variable_independent (t:=t) (u:=u) (-3) (B:ℚ)⁻¹ (by norm_num)
    (by simp [hB]) S hs J hj hcard g (Interp20.variable_nodes hc hh g (fun l => J l-W+1))
  obtain ⟨col,hci,hd⟩ := Interp20.select_minor _ hi e
  refine ⟨fun j => (col j).1,fun j => (col j).2.val,fun j => (col j).2.isLt,?_,?_⟩
  · intro i j h
    apply hci
    have he : (col i).1 = (col j).1 := Fin.ext (congrArg Prod.fst h)
    have hm : (col i).2.val = (col j).2.val := congrArg Prod.snd h
    have ext' (x y : (a : Fin H) × Fin (J a)) (h₁ : x.1 = y.1)
        (h₂ : x.2.val = y.2.val) : x = y := by
      rcases x with ⟨a,b⟩
      rcases y with ⟨a',b'⟩
      change a = a' at h₁
      subst a'
      exact Sigma.ext rfl (heq_of_eq (Fin.ext h₂))
    exact ext' _ _ he hm
  · apply (Int.cast_ne_zero (α:=ℚ)).mp
    rw [clearDenom ℚ hB]
    apply mul_ne_zero (pow_ne_zero _ (by simp [hB]))
    simpa only [Matrix.submatrix,Interp20.variable_mat,Matrix.of_apply] using hd

end Cubic850.N30
#print axioms Cubic850.N30.variableMinor
