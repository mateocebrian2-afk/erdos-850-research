import Bounds76
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Stage78
open Real Cubic850 Stage76
set_option maxHeartbeats 2000000

private theorem tangent78 {v : ℝ} (hv : 0 < v) :
    log v ≤ 5*0.694 + v/32 - 1 := by
  have H := log_le_sub_one_of_pos (show 0 < v/32 by positivity)
  rw [log_div hv.ne' (by norm_num), show (32:ℝ)=2^5 by norm_num,log_pow] at H
  norm_num at H
  linarith only [H,log_two_lt_d9]

/-- A variable height budget. Its logarithm grows linearly in √w. -/
noncomputable def target78 (v : ℝ) : ℝ := exp (0.835*v-3)

theorem large78 {v : ℝ} (hv : 28 ≤ v) : 10*v^2 ≤ target78 v := by
  have hp : 0 < v := by linarith
  have H := log_le_log (show 0 < 10*v^2 by positivity)
    (show 10*v^2 ≤ 2^4*v^2 by nlinarith only [sq_nonneg v])
  rw [log_mul (show (2:ℝ)^4 ≠ 0 by norm_num) (by positivity),log_pow,log_pow] at H
  norm_num at H
  exact (log_le_iff_le_exp (by positivity)).mp
    (by linarith only [H, tangent78 hp, log_two_lt_d9, hv])

private theorem overhead78 {v W : ℝ} (hv : 28 ≤ v) (hw : 0 < W) (hW : W ≤ 1.236*v) :
    (log (target78 v/2)+1.5)/1.098 + 2*log (2*W*(25*v))/(25*v*1.098)
    ≤ 0.761*v-1.95 := by
  have hp : 0 < v := by linarith
  have h := log_le_log (show 0 < 2*W*(25*v) by positivity)
    (show 2*W*(25*v) ≤ 2^6*v^2 by
      nlinarith only [mul_le_mul_of_nonneg_right hW hp.le,sq_nonneg v])
  rw [log_mul (show (2:ℝ)^6 ≠ 0 by norm_num) (by positivity), log_pow, log_pow] at h
  norm_num at h
  have h' : 2*log (2*W*(25*v))/(25*v*1.098) ≤ 0.03 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h,tangent78 hp,log_two_lt_d9,hv]
  rw [target78,log_div (by positivity) (by norm_num),log_exp]
  apply add_le_of_le_sub_right
  apply (div_le_iff₀ (by norm_num)).mpr
  linarith only [log_two_gt_d9,h',hv]

private theorem gap78 {v W H : ℝ} (hv : 28 ≤ v) (hw : 1.2*v ≤ W)
    (hW : W ≤ 1.236*v) (hh : 0 ≤ H) (hH : H ≤ 0.826*v) :
    upper21 W H (v^2) (1.002*W) 1.615 (25*v) (target78 v/2) <
    lower76 W W (25*v) := by
  have hp : 0 < v := by linarith
  have hw' : 0 < W := by linarith
  have ha : H*(1.002*W) ≤ 1.024*v^2 := by
    nlinarith only [mul_le_mul hH hW hw'.le (by positivity),sq_nonneg v]
  have hg : H*1.615 ≤ 1.055^2*W := by linarith only [hw,hH,hp]
  let A := √(H^2-1)*(1.002*W)/v^2
  have ha' : A ≤ 1.024 := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_trans _ ha
    exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨hh,by linarith⟩) (by positivity)
  have hc' : √(A^2 + (0.631*1.615)^2) ≤ 1.445 := by
    have hu : 0 ≤ A := by unfold A; positivity
    apply sqrt_le_iff.mpr
    exact ⟨by norm_num, by nlinarith only [ha',hu]⟩
  have hr : √(W*(W^2-1)*H*1.615) ≤ 1.055*W^2 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ W^3 by positivity),
      show 0 ≤ W*H by positivity]
  have hs : A+0.631*1.615+√(A^2+(0.631*1.615)^2) ≤ 1.024+0.631*1.615+1.445 :=
    add_le_add (add_le_add_right ha' _) hc'
  have hu := mul_le_mul (div_le_div_of_nonneg_right hr (show (0:ℝ) ≤ 12 by norm_num))
    hs (by unfold A; positivity) (by positivity)
  have he : W/(25*v) ≤ 0.002*W := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hv hw'.le,hw']
  have hl := overhead78 hv hw' hW
  have hgap : 1.055*W/12 * (1.024+0.631*1.615+1.445) + (0.761*v-1.95)/2
      < 5/8*W-1-0.002 := by linarith only [hw,hv]
  unfold upper21 lower76
  dsimp only
  unfold A at hu
  linarith only [hu, mul_le_mul_of_nonneg_right hl hw'.le,he,
    mul_lt_mul_of_pos_right hgap hw']

/-- This plan is valid for the entire real half-line w ≥ 784. -/
theorem plan78 {t : ℕ} {w : ℝ} (hw : 784 ≤ w) (ht : 31*w ≤ t) :
    feasible76 t w (1+target78 (√w)/w) := by
  let v := √w
  have hv : 28 ≤ v :=
    (le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hw])
  have he : v^2 = w := sq_sqrt (by positivity)
  have hp : 0 < v := by linarith only [hv]
  let W := ⌈1.2*v⌉₊
  let H := ⌈0.79*v⌉₊
  have hW : 1.2*v ≤ (W:ℝ) := Nat.le_ceil _
  have hH : 0.79*v ≤ (H:ℝ) := Nat.le_ceil _
  have hW' : (W:ℝ) ≤ 1.236*v := by
    unfold W
    linarith only [hv, Nat.ceil_lt_add_one (show 0 ≤ 1.2*v by positivity)]
  have hH' : (H:ℝ) ≤ 0.826*v := by
    unfold H
    linarith only [hv, Nat.ceil_lt_add_one (show 0 ≤ 0.79*v by positivity)]
  have hwp : 0 < (W:ℝ) := by linarith only [hp,hW]
  have hhp : 0 < (H:ℝ) := by linarith only [hp,hH]
  let K := ⌊(t:ℝ)/W⌋₊
  have ht' : (25*v+1)*(W:ℝ) ≤ (t:ℝ) := by
    nlinarith only [ht, he, hW', mul_le_mul_of_nonneg_right hW' hp.le,
      mul_le_mul_of_nonneg_right hv hp.le, hp]
  have hK : 25*v ≤ (K:ℝ) := by
    have hu := (le_div_iff₀ hwp).mpr ht'
    unfold K
    linarith only [hu, Nat.lt_floor_add_one ((t:ℝ)/W)]
  have hL : 0 < 1+target78 v/w := by unfold target78; positivity
  have hbudget : w*(1+target78 v/w) ≤ 1.1*target78 v := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity : w ≠ 0)]
    linarith only [large78 hv,he]
  change feasible76 t w (1+target78 v/w)
  refine ⟨W,H,K,W,1.002*W,1.615,25*v,target78 v/2,?_,?_,?_,?_,hK,le_rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hwp
  · have : (2:ℝ) ≤ W := by linarith only [hv,hW]
    exact_mod_cast this
  · exact_mod_cast hhp
  · linarith only [hv]
  · linarith only [hwp]
  · rw [mul_comm]
    exact (le_div_iff₀ hwp).mp (Nat.floor_le (by positivity))
  · have hu : (t:ℝ) < ((K:ℝ)+1)*W :=
      (div_lt_iff₀ hwp).mp (Nat.lt_floor_add_one _)
    have h500 : (500:ℝ) ≤ K := by linarith only [hv,hK]
    nlinarith only [hu, mul_le_mul_of_nonneg_right h500 hwp.le]
  · have h₁ : (W:ℝ)/H ≤ 1.565 :=
      (div_le_iff₀ hhp).mpr (by linarith only [hW',hH,hp])
    have h₂ : (W:ℝ)/(25*v) ≤ 0.05 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hW',hp])
    linarith only [h₁,h₂]
  · linarith only [large78 hv,he,hw]
  · have ha : ((H:ℝ)-1)*(1.002*W) ≤ 1.024*w := by
      nlinarith only [he,mul_le_mul hH' hW' hwp.le (by positivity),hwp,sq_nonneg v]
    linarith only [mul_le_mul_of_nonneg_right ha hL.le,hbudget,large78 hv,he,hw]
  · linarith only [hbudget,large78 hv,he,hw]
  · have ha : (H:ℝ)/w ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hH',hv,he]
    have hb : 0.631*1.615/(W:ℝ) ≤ 1/2 := by
      apply (div_le_iff₀ hwp).mpr
      linarith only [hv,hW]
    linarith only [ha,hb]
  · have hg := gap78 hv hW hW' hhp.le hH'
    rw [he] at hg
    exact hg

end Stage78
#print axioms Stage78.large78
#print axioms Stage78.plan78
