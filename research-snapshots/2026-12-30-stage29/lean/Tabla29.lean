import Cuadrados29
namespace Cubic850.N29
open Finset
variable {N W R : ℕ} {S : Fin W → ℕ}
set_option linter.unusedSectionVars false

noncomputable def count (e : Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin R) (k : Fin W) (v : Fin R) : ℕ :=
  fiberSize (fun f : Fin (S k) => r (Momentos26.col e σ k f)) v

theorem fiberCount {M : ℕ} (r : Fin M → Fin R) (v : Fin R) :
    fiberSize r v = ∑ i : Fin M,if r i = v then 1 else 0 := by
  classical
  unfold fiberSize
  rw [Fintype.card_subtype,Finset.card_filter]

theorem fiberTotal {M : ℕ} (r : Fin M → Fin R) :
    ∑ v : Fin R,fiberSize r v = M := by
  classical
  simp_rw [fiberCount]
  rw [sum_comm]
  simp

theorem rowCount (e : Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin R) (k : Fin W) : ∑ v : Fin R,count e σ r k v = S k := by
  exact fiberTotal _

theorem colCount (e : Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin R) (v : Fin R) : ∑ k : Fin W,count e σ r k v = fiberSize r v := by
  classical
  unfold count
  simp_rw [fiberCount]
  let f := fun j : Fin N => if r j = v then (1:ℕ) else 0
  let g := fun j : (k : Fin W) × Fin (S k) => f ((σ.trans e).symm j)
  calc
    _ = ∑ j : (k : Fin W) × Fin (S k),g j := by rw [Fintype.sum_sigma];rfl
    _ = _ := ((σ.trans e).symm.sum_comp f)

theorem tableTotal (e : Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin R) : (∑ k : Fin W,∑ v : Fin R,count e σ r k v) = N := by
  rw [sum_comm]
  simp_rw [colCount]
  exact fiberTotal r

theorem tableSize (e : Ix (N:=N) (S:=S)) : ∑ k : Fin W,S k = N := by
  have h := Fintype.card_congr e
  simpa [Fintype.card_sigma] using h.symm

theorem countSquare3 (e : Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin 3) (hW : 0 < W) :
    (∑ k,(S k:ℝ)^2)/3 +
      3/(2*(W:ℝ))*((fiberSize r 0:ℝ)-(N:ℝ)/3)^2 ≤
      ∑ k,∑ v : Fin 3,(count e σ r k v:ℝ)^2 := by
  classical
  have h := tableThree hW (fun k => (count e σ r k 0:ℝ))
    (fun k => (count e σ r k 1:ℝ)) (fun k => (count e σ r k 2:ℝ))
  have hr (k : Fin W) : (count e σ r k 0:ℝ)+(count e σ r k 1:ℝ)+
      (count e σ r k 2:ℝ) = S k := by
    have hh := rowCount e σ r k
    simp [Fin.sum_univ_succ] at hh
    exact_mod_cast (show count e σ r k 0+count e σ r k 1+count e σ r k 2 = S k by omega)
  simp_rw [hr] at h
  have hc : (∑ k,(count e σ r k 0:ℝ)) = fiberSize r 0 := by exact_mod_cast colCount e σ r 0
  have ht : (∑ k,(S k:ℝ)) = N := by exact_mod_cast tableSize e
  rw [hc,ht] at h
  simpa only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc] using h

/-- Arithmetic lower bound in terms of actual populations; valid for every
permutation, including an assignment that minimizes a monomial exponent. -/
theorem rewardTable {p : ℕ} (hp : p.Prime) (d : ℕ) (e : Ix (N:=N) (S:=S))
    (σ : Equiv.Perm (Fin N)) (r : Fin N → Fin R) :
    (1+geom p d)*(∑ k,∑ v : Fin R,(count e σ r k v:ℝ)^2)-
      (1+geom p d+2*d)*N ≤ residueReward p e σ r := by
  classical
  have h := sum_le_sum (s:=(univ : Finset (Fin W))) (fun k _ =>
    sum_le_sum (s:=(univ : Finset (Fin R))) (fun v _ => rewardLower hp d (count e σ r k v)))
  unfold residueReward
  push_cast
  change _ ≤ ∑ k : Fin W,∑ v : Fin R,(reward p (count e σ r k v):ℝ)
  simp only [mul_sub,sub_sub,sum_sub_distrib,sum_add_distrib,←mul_sum] at h
  have ht : (∑ k,∑ v : Fin R,(count e σ r k v:ℝ)) = N := by exact_mod_cast tableTotal e σ r
  rw [ht] at h
  linarith only [h]

theorem rewardThree (d : ℕ) (e : Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin 3) (hW : 0 < W) :
    (1+geom 3 d)*((∑ k,(S k:ℝ)^2)/3 +
      3/(2*(W:ℝ))*((fiberSize r 0:ℝ)-(N:ℝ)/3)^2)-
      (1+geom 3 d+2*d)*N ≤ residueReward 3 e σ r := by
  have h := rewardTable Nat.prime_three d e σ r
  have hpos : 0 ≤ 1+geom 3 d := by unfold geom;positivity
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (countSquare3 e σ r hW) hpos) _).trans h

end Cubic850.N29
#print axioms Cubic850.N29.rewardThree
