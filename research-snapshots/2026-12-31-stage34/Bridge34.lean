import Calc34
import Cheb32
import Balance32
import Reticula30
namespace Cubic850.N32.Corners34
open Finset Set Real Momentos26
open Momentos26.Cert11 (chebPair_cast)
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
noncomputable def Ar (R T : ℝ) : ℝ := (R-T*1.5849624/2)/15
noncomputable def scoreR (i : Fin 16) (k : Fin 7) (j : Fin 4) (y R T : ℝ) : ℝ :=
  hrow k*((B:ℝ)*(ycol j+y)-Ar R T*xcol j)+(s i k:ℝ)+
    ∑ d : Fin 48,(lam i k d:ℝ)*cheb (d.val+1) ((T*xcol j+15*(ycol j+y))/(2*(F i:ℝ)))
noncomputable def envR (i : Fin 16) (j : Fin 4) (R T y : ℝ) : ℝ :=
  envList (List.finRange 7) (fun k y => scoreR i k j y R T) y
theorem A_cast (R T : ℚ) : (A R T:ℝ)=Ar R T := by unfold A Ar;push_cast;norm_num
theorem score_cast (i : Fin 16) (k : Fin 7) (j : Fin 4) (y R T : ℚ) :
    (score i k j y R T:ℝ) = scoreR i k j y R T := by
  unfold score scoreR
  push_cast
  have E₁ : (hq k:ℝ)=hrow k := by unfold hq hrow;push_cast;rfl
  have E₂ : (xq j:ℝ)=xcol j := by unfold xq xcol;push_cast;rfl
  have E₃ : (yq j:ℝ)=ycol j := by unfold yq ycol;push_cast;rfl
  rw [E₁,E₂,E₃,A_cast]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [Momentos26.Cert11.chebQ,(chebPair_cast ((T*xq j+15*(yq j+y))/(2*F i)) (d.val+1)).1]
  push_cast
  rw [E₂,E₃]
theorem env_cast (i : Fin 16) (j : Fin 4) (y R T : ℚ) :
    (envelope i j y R T:ℝ) = envR i j R T y := by
  unfold envelope envR
  generalize List.finRange 7 = l
  induction l with
  | nil => simp [envList]
  | cons k l ih =>
    simp only [List.foldr_cons,envList,Rat.cast_max,score_cast]
    rw [ih];rfl
theorem trap_cast (i : Fin 16) (j : Fin 4) (R T : ℚ) : (trap i j R T:ℝ) =
    (dq j:ℝ)/(meshes i)*(∑ k ∈ range (meshes i),
      (envR i j R T (-(dq j:ℝ)/2+k*((dq j:ℝ)/(meshes i)))+
       envR i j R T (-(dq j:ℝ)/2+(k+1)*((dq j:ℝ)/(meshes i))))/2) := by
  unfold trap
  push_cast
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [env_cast,env_cast]
  unfold mesh
  push_cast
  rfl
theorem bounds (i : Fin 16) :
    0 ≤ (low i:ℝ) ∧ (low i:ℝ) < (high i:ℝ) ∧ (high i:ℝ) ≤ 0.03 ∧ 0 < (F i:ℝ) ∧
    2*(F i:ℝ)=15.45135+(high i:ℝ)/2 := by
  have H := valid_base i
  have h₀ : 0 ≤ (low i:ℝ) := by exact_mod_cast H.1
  have h₁ : (low i:ℝ) < (high i:ℝ) := by exact_mod_cast H.2.1
  have h₂ : (high i:ℝ) ≤ 0.03 := by
    have hh : (high i:ℝ) ≤ ((0.03:ℚ):ℝ) := by exact_mod_cast H.2.2.1
    norm_num at hh ⊢
    exact hh
  have h₃ : 0 < (F i:ℝ) := by exact_mod_cast H.2.2.2.1
  refine ⟨h₀,h₁,h₂,h₃,?_⟩
  unfold F;push_cast;norm_num;ring
theorem nodeBounds (i : Fin 16) (j : Fin 4) {y T : ℝ}
    (hy : y ∈ Icc (-(dq j:ℝ)/2) ((dq j:ℝ)/2))
    (hT : T ∈ Icc (low i:ℝ) (high i:ℝ)) :
    (T*xcol j+15*(ycol j+y))/(2*(F i:ℝ)) ∈ Icc (-1:ℝ) 1 := by
  obtain ⟨hl,hh,hu,hF,hE⟩ := bounds i
  have ht := hl.trans hT.1
  have htu := hT.2
  have hy₁ := hy.1
  have hy₂ := hy.2
  have hp : 0 < 2*(F i:ℝ) := by positivity
  constructor
  · apply (le_div_iff₀ hp).mpr
    rw [show (-1:ℝ)*(2*(F i:ℝ))= -(2*(F i:ℝ)) by ring,hE]
    fin_cases j <;> norm_num [xcol,ycol,cq,dq] at hy₁ hy₂ ⊢ <;> linarith
  · apply (div_le_iff₀ hp).mpr
    rw [one_mul,hE]
    fin_cases j <;> norm_num [xcol,ycol,cq,dq] at hy₁ hy₂ ⊢ <;> linarith
theorem scoreY_cont (i : Fin 16) (k : Fin 7) (j : Fin 4) (R T : ℝ) :
    Continuous (fun y => scoreR i k j y R T) := by
  unfold scoreR
  exact ((continuous_const.mul
    ((continuous_const.mul (continuous_const.add continuous_id)).sub continuous_const)).add continuous_const).add
    (continuous_finset_sum _ (fun d _ => continuous_const.mul
      ((cheb_cont _).comp ((continuous_const.add (continuous_const.mul (continuous_const.add continuous_id))).div_const _))))
theorem envelope_cont (i : Fin 16) (j : Fin 4) (R T : ℝ) : Continuous (envR i j R T) := by
  apply envList_cont
  intro k hk
  exact scoreY_cont i k j R T
theorem envelope_nonneg (i : Fin 16) (j : Fin 4) (R T y : ℝ) : 0 ≤ envR i j R T y :=
  (envList_bound _ _ _).1
theorem curv_cast (i : Fin 16) (k : Fin 7) :
    (curvQ i k:ℝ) = N34.curvCost (fun d : Fin 48 => d.val+1) (fun d => (lam i k d:ℝ)) univ 48 := by
  unfold curvQ N34.curvCost N34.polyCoeff
  push_cast
  apply sum_congr rfl
  intro j hj
  have he : (cQ i k j:ℝ)=∑ d : Fin 48,(lam i k d:ℝ)*((d.val+1:ℕ):ℝ)*(N34.dc (d.val+1) j:ℝ) := by
    unfold cQ
    push_cast
    apply sum_congr rfl
    intro d hd
    have H := dcFast_eq d ⟨j,mem_range.mp hj⟩
    change dcFast (d.val+1) j=N34.dc (d.val+1) j at H
    rw [H]
  split_ifs with h <;> simp only [Rat.cast_neg,Rat.cast_abs,he,Nat.cast_add,Nat.cast_one]

theorem curY (i : Fin 16) (H : Params i) (k : Fin 7) :
    N34.curvCost (fun d : Fin 48 => d.val+1) (fun d => (lam i k d:ℝ)) univ 48*
      (15/(2*(F i:ℝ)))^2 ≤ (curvatureY i:ℝ) := by
  rw [←curv_cast]
  exact_mod_cast (H.2.2.2.2.2 k).2.2.1
theorem curT (i : Fin 16) (H : Params i) (k : Fin 7) :
    N34.curvCost (fun d : Fin 48 => d.val+1) (fun d => (lam i k d:ℝ)) univ 48*
      (3/2/(2*(F i:ℝ)))^2 ≤ (curvatureT i:ℝ) := by
  rw [←curv_cast]
  have hh := (H.2.2.2.2.2 k).2.2.2
  have hh' : ((curvQ i k*(3/2/(2*F i))^2 : ℚ):ℝ) ≤ (curvatureT i:ℝ) := by exact_mod_cast hh
  push_cast at hh'
  exact hh' 

theorem scoreY_convex (i : Fin 16) (H : Params i) (k : Fin 7) (j : Fin 4) (R T : ℝ)
    (hT : T ∈ Icc (low i:ℝ) (high i:ℝ)) :
    ConvexOn ℝ (Icc (-(dq j:ℝ)/2) ((dq j:ℝ)/2))
      (fun y => scoreR i k j y R T+(curvatureY i:ℝ)*y^2/2) := by
  have HH := N34.scoreConvexCombined (hrow k*(B:ℝ)) (hrow k*((B:ℝ)*ycol j-Ar R T*xcol j)+(s i k:ℝ))
    (fun d : Fin 48 => d.val+1) (fun d => (lam i k d:ℝ)) univ 48 (fun d _ => Nat.succ_le_of_lt d.isLt)
    (15/(2*(F i:ℝ))) ((T*xcol j+15*ycol j)/(2*(F i:ℝ))) (-(dq j:ℝ)/2) ((dq j:ℝ)/2) (curvatureY i:ℝ)
    (fun y hy => by convert nodeBounds i j hy hT using 1 <;> ring) (curY i H k)
  convert HH using 1
  funext y
  unfold scoreR polyScoreF Ar
  have E : 15/(2*(F i:ℝ))*y+(T*xcol j+15*ycol j)/(2*(F i:ℝ))=(T*xcol j+15*(ycol j+y))/(2*(F i:ℝ)) := by ring
  rw [E]
  ring

theorem scoreT_convex (i : Fin 16) (H : Params i) (k : Fin 7) (j : Fin 4) (y R : ℝ)
    (hy : y ∈ Icc (-(dq j:ℝ)/2) ((dq j:ℝ)/2)) :
    ConvexOn ℝ (Icc (low i:ℝ) (high i:ℝ))
      (fun T => scoreR i k j y R T+(curvatureT i:ℝ)*T^2/2) := by
  have hcur' : N34.curvCost (fun d : Fin 48 => d.val+1) (fun d => (lam i k d:ℝ)) univ 48*
      (xcol j/(2*(F i:ℝ)))^2 ≤ (curvatureT i:ℝ) := by
    by_cases h : 0 ≤ N34.curvCost (fun d : Fin 48 => d.val+1) (fun d => (lam i k d:ℝ)) univ 48
    · apply le_trans _ (curT i H k)
      apply mul_le_mul_of_nonneg_left _ h
      rw [div_pow,div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      fin_cases j <;> norm_num [xcol]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg _)).trans (by positivity)
  have HH := N34.scoreConvexCombined (hrow k*(1.5849624/30)*xcol j) (hrow k*((B:ℝ)*(ycol j+y)-R/15*xcol j)+(s i k:ℝ))
    (fun d : Fin 48 => d.val+1) (fun d => (lam i k d:ℝ)) univ 48 (fun d _ => Nat.succ_le_of_lt d.isLt)
    (xcol j/(2*(F i:ℝ))) (15*(ycol j+y)/(2*(F i:ℝ))) (low i:ℝ) (high i:ℝ) (curvatureT i:ℝ)
    (fun T hT => by convert nodeBounds i j hy hT using 1 <;> ring) hcur'
  convert HH using 1
  funext T
  unfold scoreR polyScoreF Ar
  have E : xcol j/(2*(F i:ℝ))*T+15*(ycol j+y)/(2*(F i:ℝ))=(T*xcol j+15*(ycol j+y))/(2*(F i:ℝ)) := by ring
  rw [E]
  ring

end Cubic850.N32.Corners34
