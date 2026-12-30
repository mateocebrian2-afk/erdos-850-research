import CotaAcopla31
namespace Cubic850.N31
open Finset N13V N20 N30
set_option maxHeartbeats 1500000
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

/-- Keep the actual remainder c-1152n instead of discarding it. The
linear gain covers the change of scale at finite n. -/
theorem binaryWindowVariable7 {n t c : ℕ} {B : ℤ} (hb : Odd B)
    (hcon : B^15*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (e : Index7 n) (l m : Id7 n → ℕ) (hn : 339 ≤ n) (hc : 1152*n ≤ c) (hcU : c < 1152*(n+1)) :
    ∃ a b : ℕ, (2:ℤ)^a ∣ (2:ℤ)^b*(N27.mat B t 15 e l m).det ∧
      43.952*(100*n:ℝ)^2+1.245*(100*n:ℝ)*((c:ℝ)-1152*n) ≤ (a:ℝ)-b := by
  obtain ⟨G,f,hi,hd⟩ := weightsClip hb (by decide : Odd (15:ℕ)) hcon e l m
    (170*n) (79*n) (107*n)
  let h : ℝ := 1635*(n:ℝ)-2
  have hc' : 1152*(n:ℝ) ≤ c := by exact_mod_cast hc
  have hn' : 339 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : h ≤ 2*c := by dsimp [h];linarith
  have ha : 79*n ≤ 107*n := by omega
  have hdif : (107*n-79*n:ℕ)=28*n := by omega
  have hb₁ := clipBudget G (170*n) (79*n) (107*n) ha h (1437*(n:ℝ)) (by
    rw [hdif];push_cast;dsimp [h];linarith)
  have hb₂ := budget G (170*n) (h-(c:ℝ)) (1465*(n:ℝ)-c) (by
    push_cast;dsimp [h];linarith)
  have hb₂' : (∑ i : Fin G,max (h-(c:ℝ)-((170*n:ℕ):ℝ)-↑(costB i.val)-
      ↑(clip (79*n) (107*n) (i.val/4))) 0) ≤ (1465*(n:ℝ)-c)^2/5 := by
    apply le_trans _ hb₂
    apply sum_le_sum
    intro i _
    apply max_le_max _ le_rfl
    linarith only [Nat.cast_nonneg (α:=ℝ) (clip (79*n) (107*n) (i.val/4))]
  rw [hdif] at hb₁
  have H := dual hi (wtClip c (170*n) (79*n) (107*n)) h
  simp only [Fintype.sum_sum_type,wtClip,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    max_eq_right (sub_nonpos.mpr hh),sum_const_zero,add_zero,←sub_sub] at H
  change (700*n:ℝ)*h-
    (∑ i : Fin G,max (h-170*(n:ℝ)-↑(costB i.val)-↑(clip (79*n) (107*n) (i.val/4))) 0)-
    (∑ i : Fin G,max (h-(c:ℝ)-170*(n:ℝ)-↑(costB i.val)-↑(clip (79*n) (107*n) (i.val/4))) 0) ≤
    ((∑ j,wtClip c (170*n) (79*n) (107*n) (f j):ℕ):ℝ) at H
  simp only [←sub_sub,Nat.cast_mul,Nat.cast_ofNat] at hb₁ hb₂'
  have Hs := scaleClip7 e
  refine ⟨_,_,hd,?_⟩
  dsimp [h] at H hb₁ hb₂'
  have hnn : 339*(n:ℝ) ≤ (n:ℝ)^2 := by
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ n by positivity) (show (0:ℝ) ≤ (n:ℝ)-339 by linarith)]
  have hcu : (c:ℝ) < 1152*((n:ℝ)+1) := by exact_mod_cast hcU
  have hd0 : 0 ≤ (c:ℝ)-1152*n := sub_nonneg.mpr hc'
  have hd1 : (c:ℝ)-1152*n ≤ 3.5*n := by linarith
  have hd2 := mul_nonneg hd0 (sub_nonneg.mpr hd1)
  nlinarith only [H,hb₁,hb₂',Hs,hnn,hd2]
end Cubic850.N31
#print axioms Cubic850.N31.binaryWindowVariable7
