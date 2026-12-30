import Ventana30
namespace Cubic850.N30
open Finset N13V N20
set_option maxHeartbeats 1500000
variable {N W G : ℕ} {S : Fin W → ℕ}

theorem sumSubNat (v a : ℕ) :
    (∑ j ∈ range v, (↑(j-a:ℕ):ℝ)) =
      (↑(v-a:ℕ):ℝ)*((↑(v-a:ℕ):ℝ)-1)/2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ,ih]
    by_cases h : a ≤ v
    · rw [show v+1-a = v-a+1 by omega]
      push_cast
      ring
    · rw [show v-a=0 by omega,show v+1-a=0 by omega]
      norm_num

theorem clipSum (a b v : ℕ) (hab : a ≤ b) :
    (∑ j ∈ range v,(clip a b j:ℝ)) =
      ((↑(v-a:ℕ):ℝ)*((↑(v-a:ℕ):ℝ)-1)-
       (↑(v-b:ℕ):ℝ)*((↑(v-b:ℕ):ℝ)-1))/2 := by
  have he (j : ℕ) : (clip a b j:ℝ) = (↑(j-a:ℕ):ℝ)-(↑(j-b:ℕ):ℝ) := by
    have hh : clip a b j = (j-a)-(j-b) := by unfold clip;omega
    rw [hh,Nat.cast_sub (by omega : j-b ≤ j-a)]
  simp_rw [he]
  rw [sum_sub_distrib,sumSubNat,sumSubNat]
  ring

theorem divide4Sum (f : ℕ → ℝ) (b : ℕ) :
    (∑ j ∈ range (4*b),f (j/4)) = 4*∑ j ∈ range b,f j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show 4*(b+1)=4*b+1+1+1+1 by omega,
      sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    rw [show (4*b)/4=b by omega,show (4*b+1)/4=b by omega,
      show (4*b+1+1)/4=b by omega,show (4*b+1+1+1)/4=b by omega]
    ring

/-- Exact cost of the missing portion of a clipped Newton order, with
no error depending on the (possibly very large) number of basis columns. -/
theorem deficit (G a b : ℕ) (hab : a ≤ b) :
    (∑ j : Fin G,((↑(b-a:ℕ):ℝ)-(clip a b (j.val/4):ℝ))) ≤
      2*(↑(b-a:ℕ):ℝ)*((a:ℝ)+b+1) := by
  let f (j : ℕ) : ℝ := (↑(b-a:ℕ):ℝ)-(clip a b (j/4):ℝ)
  have hpos (j : ℕ) : 0 ≤ f j := sub_nonneg.mpr (by exact_mod_cast clip_bound a b (j/4))
  rw [Fin.sum_univ_eq_sum_range (fun j => f j)]
  calc
    _ = ∑ j ∈ range G ∩ range (4*b),f j := by
      symm
      apply sum_subset inter_subset_left
      intro j hj hnot
      have hh : 4*b ≤ j := by simp only [mem_inter,mem_range] at hnot hj;omega
      have he : clip a b (j/4) = b-a := by unfold clip;omega
      simp [f,he]
    _ ≤ ∑ j ∈ range (4*b),f j :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j _ _ => hpos j)
    _ = _ := by
      unfold f
      rw [divide4Sum (fun j => (↑(b-a:ℕ):ℝ)-(clip a b j:ℝ)),sum_sub_distrib,
        sum_const,card_range,nsmul_eq_mul,clipSum a b b hab]
      simp only [Nat.sub_self,Nat.cast_zero,zero_mul,sub_zero]
      rw [Nat.cast_sub hab]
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

theorem clipBudget (G L a b : ℕ) (hab : a ≤ b) (h y : ℝ)
    (hh : h-(↑(b-a:ℕ):ℝ)+2 ≤ y+L) :
    (∑ i : Fin G,max (h-((L:ℝ)+↑(costB i.val)+↑(clip a b (i.val/4)))) 0) ≤
      y^2/5+2*(↑(b-a:ℕ):ℝ)*((a:ℝ)+b+1) := by
  have H := sum_le_sum (s:=(univ : Finset (Fin G))) (fun i _ =>
    show max (h-((L:ℝ)+↑(costB i.val)+↑(clip a b (i.val/4)))) 0 ≤
      max (h-(↑(b-a:ℕ):ℝ)-((L:ℝ)+↑(costB i.val))) 0+
        ((↑(b-a:ℕ):ℝ)-(clip a b (i.val/4):ℝ)) from by
          apply max_le
          · linarith only [le_max_left (h-(↑(b-a:ℕ):ℝ)-((L:ℝ)+↑(costB i.val))) 0]
          · exact add_nonneg (le_max_right _ _) (sub_nonneg.mpr (by exact_mod_cast clip_bound a b (i.val/4))))
  rw [sum_add_distrib] at H
  have H₁ := budget G L (h-(↑(b-a:ℕ):ℝ)) y hh
  have H₂ := deficit G a b hab
  linarith only [H,H₁,H₂]

theorem sumClipRows (e : N27.Ix (N:=N) (S:=S)) (a b : ℕ) (hab : a ≤ b) :
    (∑ i,(clip a b (e i).2.val:ℝ)) =
     ∑ k,((↑(S k-a:ℕ):ℝ)*((↑(S k-a:ℕ):ℝ)-1)-
       (↑(S k-b:ℕ):ℝ)*((↑(S k-b:ℕ):ℝ)-1))/2 := by
  rw [e.sum_comp (fun j => (clip a b j.2.val:ℝ)),Fintype.sum_sigma]
  apply sum_congr rfl
  intro k _
  rw [Fin.sum_univ_eq_sum_range (fun j => (clip a b j:ℝ)),clipSum a b (S k) hab]

theorem clipRows7 {n : ℕ} (e : Index7 n) :
    (∑ i,(clip (79*n) (107*n) (e i).2.val:ℝ)) ≤ 5488*(n:ℝ)^2 := by
  rw [sumClipRows e (79*n) (107*n) (by omega)]
  norm_num [Fin.sum_univ_succ,sizes]
  have h23 : 23*n-79*n=0 := by omega
  have h23' : 23*n-107*n=0 := by omega
  have h93 : 93*n-79*n=14*n := by omega
  have h93' : 93*n-107*n=0 := by omega
  have h149 : 149*n-79*n=70*n := by omega
  have h149' : 149*n-107*n=42*n := by omega
  have h170 : 170*n-79*n=91*n := by omega
  have h170' : 170*n-107*n=63*n := by omega
  rw [h23,h23',h93,h93',h149,h149',h170,h170']
  push_cast
  nlinarith only [Nat.cast_nonneg (α:=ℝ) n]

theorem scaleClip7 {n : ℕ} (e : Index7 n) :
    (↑(∑ i,((170*n-((e i).2.val-clip (79*n) (107*n) (e i).2.val))+4*(e i).2.val)):ℝ) ≤
      700*(n:ℝ)*170*n+3*(91658*(n:ℝ)^2-700*n)/2+5488*(n:ℝ)^2 := by
  have he (i : Id7 n) : (170*n-((e i).2.val-clip (79*n) (107*n) (e i).2.val))+4*(e i).2.val =
      170*n+3*(e i).2.val+clip (79*n) (107*n) (e i).2.val := by
    have := (e i).2.isLt.trans_le (sizesLimit n (e i).1)
    have := clip_le (79*n) (107*n) (e i).2.val
    omega
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  push_cast
  -- Express the derivative order sum via the generic block identity.
  have hs := sumOrders e
  rw [sizesSq] at hs
  push_cast at hs
  push_cast at *
  have ht := clipRows7 e
  linarith! only [hs,ht]

/-- Concrete new binary valuation: a gain of 0.027 K² over binary7. -/
theorem binaryWindow7 {n t c : ℕ} {B : ℤ} (hb : Odd B)
    (hcon : B^15*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (e : Index7 n) (l m : Id7 n → ℕ) (hn : 339 ≤ n) (hc : 1152*n ≤ c) :
    ∃ a b : ℕ, (2:ℤ)^a ∣ (2:ℤ)^b*(N27.mat B t 15 e l m).det ∧
      43.952*(100*n:ℝ)^2 ≤ (a:ℝ)-b := by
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
  have hb₂ := budget G (170*n) (h-(c:ℝ)) (313*(n:ℝ)) (by
    push_cast;dsimp [h];linarith)
  have hb₂' : (∑ i : Fin G,max (h-(c:ℝ)-((170*n:ℕ):ℝ)-↑(costB i.val)-
      ↑(clip (79*n) (107*n) (i.val/4))) 0) ≤ (313*(n:ℝ))^2/5 := by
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
  nlinarith only [H,hb₁,hb₂',Hs,hnn]
end Cubic850.N30
#print axioms Cubic850.N30.binaryWindow7
