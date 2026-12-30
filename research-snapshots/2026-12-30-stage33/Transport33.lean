import Balance32
namespace Cubic850.N32.Revision33
open Finset Matrix Real Momentos26 N30
set_option maxHeartbeats 1500000
theorem verticalCentered {n : ℕ} (hn : 334 ≤ n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) :
    (∑ j : Id7 n,((shifts n (l j):ℝ)+(m j:ℝ))) -17.5*(100*n:ℝ) ≤ 7.21075*(100*n:ℝ)^2 := by
  have H := gridSumLe l m hm hi (fun i j => (shifts n i:ℝ)+j) (by intro i j;positivity)
  have he (i : Fin 4) : (∑ j : Fin (heights n i),((shifts n i:ℝ)+(j.val:ℝ))) =
    (heights n i:ℝ)*(shifts n i:ℝ)+(heights n i:ℝ)*((heights n i:ℝ)-1)/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (shifts n i:ℝ)+(j:ℝ)),sum_add_distrib,
      sum_const,card_range,nsmul_eq_mul]
    have hh := sumSubNat (heights n i) 0
    simp only [Nat.sub_zero] at hh
    rw [hh]
  simp_rw [he] at H
  norm_num [Fin.sum_univ_succ,heights,shifts] at H ⊢
  have hn' : 334 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnn := mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n:ℝ) by positivity)
  have h := mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hn')
  nlinarith only [H,hn',hnn,h]

theorem transportShiftUpper {n : ℕ} (hn : 334 ≤ n) (e : Index7 n)
    (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j)))
    (σ τ : Equiv.Perm (Id7 n))
    (hmax : ∀ σ',dotAny e (fun j => (l j).val) σ' ≤ dotAny e (fun j => (l j).val) τ)
    (Q A : ℝ) (hA : 0 ≤ A) (hQ : log Q ≤ A*(100*n:ℝ)*log 2) :
    ((dotAny e (fun j => (l j).val) τ:ℝ)-dotAny e (fun j => (l j).val) σ)*log Q+
      (dotAny e (fun j => shifts n (l j)+m j) σ:ℝ)*log 3-52.5*(100*n:ℝ)*log 3 ≤
    (100*n:ℝ)*(∑ j,hrow (e (σ j)).1*(1.584964*ordinate n (l j) (m j)-A*xcol (l j)))*log 2+
    (10.0304*A+3*7.21075*1.584964+0.000041)*(100*n:ℝ)^2*log 2 := by
  let K : ℝ := 100*n
  have hK : 0 < K := by dsimp [K];positivity
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  let X (σ' : Equiv.Perm (Id7 n)) := ∑ j,hrow (e (σ' j)).1*xcol (l j)
  let Y : ℝ := ∑ j,hrow (e (σ j)).1*ordinate n (l j) (m j)
  let V : ℝ := ∑ j : Id7 n,((shifts n (l j):ℝ)+(m j:ℝ))
  have hXσ : X σ = _ := dotHorizontal e σ l
  have hXτ : X τ = _ := dotHorizontal e τ l
  have hv : V-17.5*K ≤ 7.21075*K^2 := verticalCentered hn l m hm hi
  have hv0 : 0 ≤ V := by dsimp [V];positivity
  have hY : -21.651*K ≤ Y := signedYBound hn e σ l m hm
  have hVert : K*Y = _ := dotVertical hn e σ l m
  have hhor : X τ ≤ 10.0304*K := horizontalSum hn e τ l m hm hi
  have hdiff : 0 ≤ (dotAny e (fun j => (l j).val) τ:ℝ)-dotAny e (fun j => (l j).val) σ := sub_nonneg.mpr (by exact_mod_cast hmax σ)
  have hH := mul_le_mul_of_nonneg_left hQ hdiff
  change _ ≤ _*(A*K*log 2) at hH
  have hD : ((dotAny e (fun j => (l j).val) τ:ℝ)-dotAny e (fun j => (l j).val) σ) = X τ-X σ := by linarith only [hXτ,hXσ]
  have hH' := mul_le_mul_of_nonneg_right hhor (show 0 ≤ A*K*log 2 by positivity)
  have hB0 : 0 ≤ 1.584964*log 2-log 3 := sub_nonneg.mpr log3Upper
  have hB1 : 1.584964*log 2-log 3 ≤ 0.0000016*log 2 := by linarith only [N31.log3Sharp]
  have hBY := mul_le_mul_of_nonneg_right hY hB0
  have hBE := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ 21.651*K by positivity)
  have hYE : Y*log 3 ≤ 1.584964*Y*log 2+0.00004*K*log 2 := by
    nlinarith only [hBY,hBE,mul_nonneg hK.le h2.le]
  have hYE' := mul_le_mul_of_nonneg_left hYE hK.le
  have hV₁ := mul_le_mul_of_nonneg_left log3Upper (show 0 ≤ 3*V by positivity)
  have hV₂ := mul_le_mul_of_nonneg_right hv (show 0 ≤ 3*1.584964*log 2 by positivity)
  have hV₃ := mul_le_mul_of_nonneg_left N31.log3Sharp (show 0 ≤ 52.5*K by positivity)
  have hV₄ : 0.000084*K*log 2 ≤ 0.000001*K^2*log 2 := by
    have hn' : 334 ≤ (n:ℝ) := by exact_mod_cast hn
    have hk : 84 ≤ K := by dsimp [K];linarith
    have hh := mul_le_mul_of_nonneg_right hk (show 0 ≤ 0.000001*K*log 2 by positivity)
    linarith only [hh]
  have hVE : 3*V*log 3-52.5*K*log 3 ≤
      3*7.21075*1.584964*K^2*log 2+0.000001*K^2*log 2 := by
    linarith only [hV₁,hV₂,hV₃,hV₄]
  have hsum : (∑ j,hrow (e (σ j)).1*(1.584964*ordinate n (l j) (m j)-A*xcol (l j))) =
      1.584964*Y-A*X σ := by
    unfold X Y
    simp_rw [mul_sub,show ∀ x y z : ℝ,x*(y*z)=y*(x*z) by intros;ring, sum_sub_distrib,←mul_sum]
  rw [hsum]
  change _+_-52.5*K*log 3 ≤ K*(1.584964*Y-A*X σ)*log 2+_*K^2*log 2
  have hE := congrArg (fun w : ℝ => w*(A*K*log 2)) hD
  have hV' := congrArg (fun w : ℝ => w*log 3) hVert
  linarith only [hH,hH',hE,hYE',hVE,hV']


end Cubic850.N32.Revision33
#print axioms Cubic850.N32.Revision33.transportShiftUpper
