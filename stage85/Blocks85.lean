import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
namespace Stage85
open Matrix Finset
set_option maxHeartbeats 1300000

/-- Block i has layer exponent R-i. Its local weight is chosen to
    minimize the scaled entry exponent in its own column block. -/
private def tilt85 (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => tilt85 H i + H*(i+1)

private theorem tiltLower85 (H R j v : ℕ) (hj : j ≤ R)
    (hl : H*j ≤ v) (hu : v < H*(j+1)) :
    ∀ i ≤ R, tilt85 H j + (R-j)*v ≤ tilt85 H i + (R-i)*v ∧
      (j < i → tilt85 H j + (R-j)*v < tilt85 H i + (R-i)*v) := by
  intro i hi
  rcases le_or_gt i j with hij|hij
  · refine ⟨?_,fun h => False.elim (by omega)⟩
    suffices ∀ m, i ≤ m → m ≤ j → tilt85 H m + (R-m)*v ≤ tilt85 H i + (R-i)*v from
      this j hij le_rfl
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m hm ih =>
      intro hb
      have h := ih (by omega)
      have hd := (Nat.mul_le_mul_left H hb).trans hl
      have he : (R-m)*v=(R-(m+1))*v+v := by
        conv => lhs;lhs;rw [show R-m=R-(m+1)+1 by omega]
        ring
      rw [tilt85]
      omega
  · suffices tilt85 H j + (R-j)*v < tilt85 H i + (R-i)*v from ⟨this.le,fun _ => this⟩
    have step (m : ℕ) (ha : j ≤ m) (hb : m < R) :
        tilt85 H m+(R-m)*v < tilt85 H (m+1)+(R-(m+1))*v := by
      have hd : v < H*(m+1) := hu.trans_le (Nat.mul_le_mul_left H (Nat.succ_le_succ ha))
      have he : (R-m)*v=(R-(m+1))*v+v := by
        conv => lhs;lhs;rw [show R-m=R-(m+1)+1 by omega]
        ring
      rw [tilt85]
      omega
    induction i,hij using Nat.le_induction with
    | base => exact step j le_rfl hi
    | succ i hi' ih => exact (ih (by omega)).trans (step i (by omega) (by omega))

/-- After extracting the row and column powers, the matrix is upper
    block triangular modulo p. This avoids any assumption about the
    individual binomial coefficients being nonzero. -/
theorem blocks85 {n p : ℕ} (hp : p.Prime) (R H : ℕ) (u v : Fin n → ℕ)
    (hu : ∀ i, u i ≤ R) (hlo : ∀ j, H*u j ≤ v j) (hhi : ∀ j, v j < H*(u j+1))
    (C A : Matrix (Fin n) (Fin n) ℤ)
    (he : ∀ i j, C i j = (p:ℤ)^((R-u i)*v j) * A i j)
    (hblock : ∀ k ∈ univ.image u,
      ((A.map (fun x => (x:ZMod p))).toSquareBlock u k).det ≠ 0) : C.det ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let t (i : Fin n) := tilt85 H (u i)
  let a (i j : Fin n) := t i + (R-u i)*v j
  have ha (i j : Fin n) : a j j ≤ a i j ∧ (u j < u i → a j j < a i j) :=
    tiltLower85 H R (u j) (v j) (hu j) (hlo j) (hhi j) (u i) (hu i)
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    (p:ℤ)^(a i j - a j j) * A i j
  let B := D.map (fun x => (x:ZMod p))
  have hB : B.BlockTriangular u := by
    intro i j h
    have hh := (ha i j).2 h
    simp [B,D,zero_pow (show a i j - a j j ≠ 0 by omega)]
  have heq (k : ℕ) : B.toSquareBlock u k =
      (A.map (fun x => (x:ZMod p))).toSquareBlock u k := by
    ext i j : 1
    have hij := i.property.trans j.property.symm
    have hh : a i.val j.val = a j.val j.val := by simp only [a,t,hij]
    change ((D i.val j.val:ℤ):ZMod p) = (A i.val j.val:ZMod p)
    simp [D,hh]
  have hD : D.det ≠ 0 := by
    have hb : B.det ≠ 0 := by
      rw [hB.det]
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      rw [heq]
      exact hblock k hk
    intro h
    apply hb
    change (D.map (fun x => (x:ZMod p))).det = 0
    rw [←Int.cast_det,h,Int.cast_zero]
  have hId : (Matrix.of fun i j => (p:ℤ)^(t i) * C i j) =
      (Matrix.of fun i j => (p:ℤ)^(a j j) * D i j) := by
    ext i j : 1
    simp only [he,D,of_apply,←mul_assoc,←pow_add,Nat.add_sub_of_le (ha i j).1,a]
  have hf := congrArg Matrix.det hId
  rw [Matrix.det_mul_column,Matrix.det_mul_row] at hf
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have hh : (∏ j, (p:ℤ)^(a j j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hp0)
  intro h
  rw [h,mul_zero] at hf
  exact mul_ne_zero hh hD hf.symm

end Stage85
#print axioms Stage85.blocks85
