import SumaB13V

namespace Cubic850.N13V
open Finset N20
variable {n c G : ℕ}
private theorem budgetB36 (G L : ℕ) (h y : ℝ) (hh : h + 2 ≤ y+L) :
    ∑ i : Fin G, max (h-((L:ℝ)+↑(costB i.val))) 0 ≤ y^2/(2*(5/2)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => max (h-((L:ℝ)+↑(costB i))) 0)]
  apply le_trans _ (cap G y (5/2) (by norm_num))
  apply sum_le_sum
  intro i _
  apply max_le_max _ le_rfl
  have hi : 5*i ≤ 2*costB i+1 := by unfold costB;omega
  have hi' : 5*(i:ℝ) ≤ 2*(costB i:ℝ)+1 := by exact_mod_cast hi
  linarith

theorem lowerB36 (e : Index n) (hK : 25000 ≤ 5*n) (hc : 46*n ≤ c)
    {f : Id n → Idx G (5*(5*n))} (hi : Function.Injective f) :
    21.80*(5*n:ℝ)^2 ≤ ((∑ j, wtB c (7*n) (f j):ℕ):ℝ) -
      ↑(∑ i, ((7*n-(e i).2.val)+4*(e i).2.val):ℕ) := by
  rw [sumaEscala e]
  let h := 12.25*(5*n:ℝ)-2
  have hn : (5000:ℝ) ≤ n := by exact_mod_cast (show 5000 ≤ n by omega)
  have hc' : 46*(n:ℝ) ≤ c := by exact_mod_cast hc
  have hh : h ≤ 2*c := by unfold h;linarith
  have h1 := budgetB36 G (7*n) h (10.85*(5*n:ℝ)) (by unfold h;push_cast;linarith)
  have h2 := budgetB36 G (7*n) (h-c) (1.65*(5*n:ℝ)) (by unfold h;push_cast;linarith)
  have hl := dual hi (wtB c (7*n)) h
  simp only [Fintype.sum_sum_type,wtB,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    max_eq_right (sub_nonpos.mpr hh),sum_const_zero,add_zero,←sub_sub] at hl
  simp only [Nat.cast_mul,Nat.cast_ofNat,←sub_sub] at h1 h2
  have hm := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  unfold h at h1 h2 hl
  linarith! only [h1,h2,hl,hm,hn]

end Cubic850.N13V
#print axioms Cubic850.N13V.lowerB36
