import Peso30
namespace Cubic850.N30
open Finset N20 N13V
variable {N W G : ℕ} {S : Fin W → ℕ}

/-- The sum of the derivative orders of an arbitrary block profile. -/
theorem sumOrders (e : N27.Ix (N:=N) (S:=S)) :
    (↑(∑ i, (e i).2.val):ℝ) = ((∑ k,(S k:ℝ)^2)-N)/2 := by
  have eq (a : ℕ) : ∑ i ∈ range a, (i:ℝ) = a*((a:ℝ)-1)/2 := by
    induction a with
    | zero => simp
    | succ a ih => rw [sum_range_succ,ih];push_cast;ring
  have aux (a : ℕ) : (∑ i : Fin a, (i.val:ℝ)) = a*((a:ℝ)-1)/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)),eq]
  rw [e.sum_comp (fun j => j.2.val),Fintype.sum_sigma]
  simp only [Nat.cast_sum,aux]
  have h : (∑ k,(S k:ℝ)) = N := by exact_mod_cast N29.tableSize e
  simp_rw [mul_sub,mul_one,←pow_two]
  rw [←sum_div,sum_sub_distrib,h]

theorem sumScale (e : N27.Ix (N:=N) (S:=S)) (L : ℕ) (hL : ∀ k,S k ≤ L) :
    (↑(∑ i, ((L-(e i).2.val)+4*(e i).2.val)):ℝ) =
      (N:ℝ)*L+3*((∑ k,(S k:ℝ)^2)-N)/2 := by
  have hf (i : Fin N) : (L-(e i).2.val)+4*(e i).2.val = L+3*(e i).2.val := by
    have := (e i).2.isLt.trans_le (hL (e i).1)
    omega
  simp_rw [hf]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_id,sumOrders]
  ring

private theorem budget (G L : ℕ) (h y : ℝ) (hh : h + 2 ≤ y+L) :
    ∑ i : Fin G, max (h-((L:ℝ)+↑(costB i.val))) 0 ≤ y^2/5 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => max (h-((L:ℝ)+↑(costB i))) 0)]
  have hc := cap G y (5/2) (by norm_num)
  norm_num at hc
  apply le_trans _ hc
  apply sum_le_sum
  intro i _
  apply max_le_max _ le_rfl
  have hi : 5*i ≤ 2*costB i+1 := by unfold costB;omega
  have hi' : 5*(i:ℝ) ≤ 2*(costB i:ℝ)+1 := by exact_mod_cast hi
  linarith

/-- Dual energy of two Newton layers. No restriction on the relation
between the exponents t,u, the number of blocks W, or the sizes S. -/
theorem lowerAny (e : N27.Ix (N:=N) (S:=S)) {c L : ℕ}
    (hL : ∀ k,S k ≤ L) {f : Fin N → Idx G N} (hi : Function.Injective f)
    (h y z : ℝ) (hh : h ≤ 2*c) (hy : h+2 ≤ y+L) (hz : h-c+2 ≤ z+L) :
    (N:ℝ)*h-y^2/5-z^2/5-(N:ℝ)*L-3*((∑ k,(S k:ℝ)^2)-N)/2 ≤
      ((∑ j,wtB c L (f j):ℕ):ℝ)-↑(∑ i,((L-(e i).2.val)+4*(e i).2.val):ℕ) := by
  rw [sumScale e L hL]
  have h1 := budget G L h y hy
  have h2 := budget G L (h-c) z hz
  have hl := dual hi (wtB c L) h
  simp only [Fintype.sum_sum_type,wtB,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    max_eq_right (sub_nonpos.mpr hh),sum_const_zero,add_zero,←sub_sub] at hl
  simp only [←sub_sub] at h1 h2
  change (N:ℝ)*h- (∑ x : Fin G,max (h-L-(costB x.val:ℝ)) 0)-(∑ x : Fin G,max (h-c-L-(costB x.val:ℝ)) 0) ≤ ((∑ j,wtB c L (f j):ℕ):ℝ) at hl
  linarith only [hl,h1,h2]

/-- Binary divisibility and an explicit real certificate for its exponent. -/
theorem binaryAny {t u c : ℕ} {B : ℤ} (hb : Odd B) (hu : Odd u)
    (hcon : B^u*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (e : N27.Ix (N:=N) (S:=S)) (l m : Fin N → ℕ) (L : ℕ)
    (hL : ∀ k,S k ≤ L) (h y z : ℝ)
    (hh : h ≤ 2*c) (hy : h+2 ≤ y+L) (hz : h-c+2 ≤ z+L) :
    ∃ a b : ℕ, (2:ℤ)^a ∣ (2:ℤ)^b*(N27.mat B t u e l m).det ∧
      (N:ℝ)*h-y^2/5-z^2/5-(N:ℝ)*L-3*((∑ k,(S k:ℝ)^2)-N)/2 ≤ (a:ℝ)-b := by
  obtain ⟨G,f,hi,hd⟩ := weightsAny hb hu hcon e l m L
  exact ⟨_,_,hd,lowerAny e hL hi h y z hh hy hz⟩

end Cubic850.N30
#print axioms Cubic850.N30.binaryAny
