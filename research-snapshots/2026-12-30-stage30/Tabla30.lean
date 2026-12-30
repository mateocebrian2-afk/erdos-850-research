import Binaria30
namespace Cubic850.N30
open Finset N29
variable {N W R : ℕ} {S : Fin W → ℕ}

/-- The two-way quadratic decomposition retains the imbalance of every
column as well as that of every row. (No equal-column assumption.) -/
theorem tableSquares (x : Fin W → Fin R → ℝ) (s : Fin W → ℝ)
    (c : Fin R → ℝ) (n : ℝ)
    (hr : ∀ k,∑ v,x k v = s k) (hc : ∀ v,∑ k,x k v = c v)
    (hn : ∑ k,s k = n) (hW : 0 < W) (hR : 0 < R) :
    (∑ k,s k^2)/(R:ℝ)+(∑ v,(c v-n/(R:ℝ))^2)/(W:ℝ) ≤
      ∑ k,∑ v,(x k v)^2 := by
  let y (k : Fin W) (v : Fin R) := x k v-s k/(R:ℝ)
  have hWr : 0 < (W:ℝ) := by exact_mod_cast hW
  have hRr : 0 < (R:ℝ) := by exact_mod_cast hR
  have he (k : Fin W) : (∑ v,(y k v)^2) = (∑ v,(x k v)^2)-s k^2/(R:ℝ) := by
    have hh : ∑ v,(y k v)^2 =
      ∑ v,((x k v)^2-2*(s k/(R:ℝ))*x k v+(s k/(R:ℝ))^2) := by
      apply sum_congr rfl
      intro v _
      dsimp [y]
      ring
    rw [hh,sum_add_distrib,sum_sub_distrib,←mul_sum,hr,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  have hy (v : Fin R) : ∑ k,y k v = c v-n/(R:ℝ) := by
    simp only [y,sum_sub_distrib,←sum_div,hc,hn]
  have hcol (v : Fin R) : (c v-n/(R:ℝ))^2/(W:ℝ) ≤ ∑ k,(y k v)^2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin W))
      (fun k => y k v) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hy] at hh
    exact (div_le_iff₀ hWr).mpr (by simpa [mul_comm] using hh)
  have h := sum_le_sum (s:=univ) (fun v _ => hcol v)
  rw [←sum_div,sum_comm] at h
  simp_rw [he] at h
  rw [sum_sub_distrib,←sum_div] at h
  linarith only [h]

theorem countSquares (e : Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin R) (hW : 0 < W) (hR : 0 < R) :
    (∑ k,(S k:ℝ)^2)/(R:ℝ)+
      (∑ v,((fiberSize r v:ℝ)-(N:ℝ)/(R:ℝ))^2)/(W:ℝ) ≤
      ∑ k,∑ v : Fin R,(count e σ r k v:ℝ)^2 := by
  apply tableSquares (fun k v => (count e σ r k v:ℝ)) (fun k => (S k:ℝ))
    (fun v => (fiberSize r v:ℝ)) (N:ℝ) ?_ ?_ ?_ hW hR
  · intro k
    dsimp
    exact_mod_cast rowCount e σ r k
  · intro v
    dsimp
    exact_mod_cast colCount e σ r v
  · dsimp
    exact_mod_cast tableSize e

theorem rewardColumns {p : ℕ} (hp : p.Prime) (d : ℕ)
    (e : Ix (N:=N) (S:=S)) (σ : Equiv.Perm (Fin N))
    (r : Fin N → Fin R) (hW : 0 < W) (hR : 0 < R) :
    (1+geom p d)*((∑ k,(S k:ℝ)^2)/(R:ℝ)+
      (∑ v,((fiberSize r v:ℝ)-(N:ℝ)/(R:ℝ))^2)/(W:ℝ))-
      (1+geom p d+2*d)*N ≤ residueReward p e σ r := by
  have h := rewardTable hp d e σ r
  have hpos : 0 ≤ 1+geom p d := by unfold geom;positivity
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (countSquares e σ r hW hR) hpos) _).trans h

/-- Population capacity for each column with variable height. -/
theorem singleVariable {H : ℕ} (l m : Fin N → ℕ) (J : Fin H → ℕ)
    (hl : ∀ j,l j < H)
    (hm : ∀ j,m j < J ⟨l j,hl j⟩) (hi : Function.Injective (fun j => (l j,m j)))
    (r : Fin N → Fin R) (v : Fin R) (a : Fin H)
    (hs : ∀ i,r i = v → l i = a.val) : fiberSize r v ≤ J a := by
  classical
  let f : {j // r j = v} → Fin (J a) := fun j => ⟨m j.val,by
    have hh := hm j.val
    have he : (⟨l j.val,hl j.val⟩ : Fin H) = a := Fin.ext (hs j.val j.property)
    rwa [he] at hh⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply hi
    exact Prod.ext ((hs i.val i.property).trans (hs j.val j.property).symm) (congrArg Fin.val h)
  simpa [fiberSize] using Fintype.card_le_of_injective f hf

theorem variableCapacity3 (l m : Fin N → ℕ) (J : Fin 4 → ℕ)
    (hl : ∀ j,l j < 4) (hm : ∀ j,m j < J ⟨l j,hl j⟩)
    (hi : Function.Injective (fun j => (l j,m j))) :
    N ≤ fiberSize (residue3 l) 0 + J 1 + J 2 := by
  have h1 := singleVariable l m J hl hm hi (residue3 l) 1 1 (by
    intro i h
    have he := congrArg Fin.val h
    change l i % 3 = 1 at he
    have := hl i
    omega)
  have h2 := singleVariable l m J hl hm hi (residue3 l) 2 2 (by
    intro i h
    have he := congrArg Fin.val h
    change l i % 3 = 2 at he
    have := hl i
    omega)
  have h := fiberTotal (residue3 l)
  simp [Fin.sum_univ_succ] at h
  omega
end Cubic850.N30
#print axioms Cubic850.N30.rewardColumns
#print axioms Cubic850.N30.variableCapacity3
