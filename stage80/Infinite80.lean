import Bounds80
import Transfer80
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Stage80
open Real Cubic850 Stage77
set_option maxHeartbeats 2400000

private theorem tangent80 {v : ℝ} (hv : 0 < v) :
    log v ≤ 5*0.694 + v/32 - 1 := by
  have H := log_le_sub_one_of_pos (show 0 < v/32 by positivity)
  rw [log_div hv.ne' (by norm_num), show (32:ℝ)=2^5 by norm_num,log_pow] at H
  norm_num at H
  linarith only [H,log_two_lt_d9]

/-- A variable height budget. Its logarithm grows linearly in √w. -/
noncomputable def target80 (v : ℝ) : ℝ := exp (v-4)

theorem large80 {v : ℝ} (hv : 36 ≤ v) : 100*v^2 ≤ target80 v := by
  have hp : 0 < v := by linarith
  have H := log_le_log (show 0 < 100*v^2 by positivity)
    (show 100*v^2 ≤ 2^7*v^2 by nlinarith only [sq_nonneg v])
  rw [log_mul (show (2:ℝ)^7 ≠ 0 by norm_num) (by positivity),log_pow,log_pow] at H
  norm_num at H
  exact (log_le_iff_le_exp (by positivity)).mp
    (by linarith only [H, tangent80 hp, log_two_lt_d9, hv])

private theorem overhead80 {v W : ℝ} (hv : 36 ≤ v) (hw : 0 < W) (hW : W ≤ 1.328*v) :
    (log (target80 v/2)+1.5)/1.098 + 2*log (2*W*(18.75*v))/(18.75*v*1.098)
    ≤ 0.911*v-2.86 := by
  have hp : 0 < v := by linarith
  have h := log_le_log (show 0 < 2*W*(18.75*v) by positivity)
    (show 2*W*(18.75*v) ≤ 2^6*v^2 by
      nlinarith only [mul_le_mul_of_nonneg_right hW hp.le,sq_nonneg v])
  rw [log_mul (show (2:ℝ)^6 ≠ 0 by norm_num) (by positivity), log_pow, log_pow] at h
  norm_num at h
  have h' : 2*log (2*W*(18.75*v))/(18.75*v*1.098) ≤ 0.04 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h,tangent80 hp,log_two_lt_d9,hv]
  rw [target80,log_div (by positivity) (by norm_num),log_exp]
  apply add_le_of_le_sub_right
  apply (div_le_iff₀ (by norm_num)).mpr
  linarith only [log_two_gt_d9,h',hv]

private theorem gap80 {v W H D : ℝ} (hv : 36 ≤ v) (hw : 1.3*v ≤ W)
    (hW : W ≤ 1.328*v) (hh : 0 ≤ H) (hH : H ≤ 0.738*v)
    (hd : 0 ≤ D) (hD : D ≤ 1.942) (hg : H*D ≤ 1.02^2*W) :
    upper21 W H (v^2) (1.232*W) D (18.75*v) (target80 v/2) <
    lower80 W (1.23*W) (18.75*v) := by
  have hp : 0 < v := by linarith
  have hw' : 0 < W := by linarith
  have ha : H*(1.232*W) ≤ 1.208*v^2 := by
    nlinarith only [mul_le_mul hH hW hw'.le (by positivity),sq_nonneg v]
  let A := √(H^2-1)*(1.232*W)/v^2
  have ha' : A ≤ 1.208 := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_trans _ ha
    exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨hh,by linarith⟩) (by positivity)
  have hc' : √(A^2 + (0.631*D)^2) ≤ 1.722 := by
    have hu : 0 ≤ A := by unfold A; positivity
    apply sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith only [pow_le_pow_left₀ hu ha' 2,pow_le_pow_left₀ hd hD 2]⟩
  have hr : √(W*(W^2-1)*H*D) ≤ 1.02*W^2 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ W^3 by positivity),
      show 0 ≤ W*H*D by positivity]
  have hs : A+0.631*D+√(A^2+(0.631*D)^2) ≤ 1.208+0.631*1.942+1.722 := by
    linarith only [ha',hD,hc']
  have hu := mul_le_mul (div_le_div_of_nonneg_right hr (show (0:ℝ) ≤ 12 by norm_num))
    hs (by unfold A; positivity) (by positivity)
  have he : 2*W/(18.75*v) ≤ 0.003*W := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hv hw'.le,hw']
  have hl := overhead80 hv hw' hW
  have hgap : 1.02*W/12 * (1.208+0.631*1.942+1.722) + (0.911*v-2.86)/2
      < (1.23-9/26*1.23^2)*W-1.5-0.003 := by linarith only [hw,hv]
  unfold upper21 lower80
  dsimp only
  unfold A at hu
  linarith only [hu, mul_le_mul_of_nonneg_right hl hw'.le,he,
    mul_lt_mul_of_pos_right hgap hw']

/-- For w ≥ 1296 the logarithm of the forced height grows at least
    as fast as √w - 4. We retain the dependence of D on H in H*D. -/
theorem plan80 {t : ℕ} {w : ℝ} (hw : 1296 ≤ w) (ht : 31*w ≤ t) :
    feasible80 t w (1+target80 (√w)/w) := by
  let v := √w
  have hv : 36 ≤ v :=
    (le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hw])
  have he : v^2 = w := sq_sqrt (by positivity)
  have hp : 0 < v := by linarith only [hv]
  let W := ⌈1.3*v⌉₊
  let H := ⌈0.71*v⌉₊
  have hW : 1.3*v ≤ (W:ℝ) := Nat.le_ceil _
  have hH : 0.71*v ≤ (H:ℝ) := Nat.le_ceil _
  have hW' : (W:ℝ) ≤ 1.328*v := by
    unfold W
    linarith only [hv, Nat.ceil_lt_add_one (show 0 ≤ 1.3*v by positivity)]
  have hH' : (H:ℝ) ≤ 0.738*v := by
    unfold H
    linarith only [hv, Nat.ceil_lt_add_one (show 0 ≤ 0.71*v by positivity)]
  have hwp : 0 < (W:ℝ) := by linarith only [hp,hW]
  have hhp : 0 < (H:ℝ) := by linarith only [hp,hH]
  let K := ⌊(t:ℝ)/(1.23*W)⌋₊
  let D := (W:ℝ)/H + (W:ℝ)/(18.75*v)
  have hd : 0 < D := by unfold D; positivity
  have hD : D ≤ 1.942 := by
    have h₁ : (W:ℝ)/H ≤ 1.871 :=
      (div_le_iff₀ hhp).mpr (by linarith only [hW',hH,hp])
    have h₂ : (W:ℝ)/(18.75*v) ≤ 0.071 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hW',hp])
    unfold D
    linarith only [h₁,h₂]
  have hg : (H:ℝ)*D ≤ 1.02^2*W := by
    unfold D
    rw [mul_add,mul_div_cancel₀ _ hhp.ne',←mul_div_assoc,←le_sub_iff_add_le',
      div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hH' hwp.le,mul_pos hp hwp]
  have ht' : (18.75*v+1)*(1.23*(W:ℝ)) ≤ (t:ℝ) := by
    nlinarith only [ht, he, hW', mul_le_mul_of_nonneg_right hW' hp.le,
      mul_le_mul_of_nonneg_right hv hp.le, hp]
  have hK : 18.75*v ≤ (K:ℝ) := by
    have hu := (le_div_iff₀ (by positivity)).mpr ht'
    unfold K
    linarith only [hu, Nat.lt_floor_add_one ((t:ℝ)/(1.23*W))]
  have hL : 0 < 1+target80 v/w := by unfold target80; positivity
  have hbudget : w*(1+target80 v/w) ≤ 1.01*target80 v := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity : w ≠ 0)]
    linarith only [large80 hv,he]
  change feasible80 t w (1+target80 v/w)
  refine ⟨W,H,K,1.23*W,1.232*W,D,18.75*v,target80 v/2,?_,?_,?_,?_,hK,?_,?_,?_,?_,le_rfl,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hwp
  · have : (2:ℝ) ≤ W := by linarith only [hv,hW]
    exact_mod_cast this
  · exact_mod_cast hhp
  · linarith only [hv]
  · linarith only [hwp]
  · linarith only [hwp]
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  · have hu : (t:ℝ) < ((K:ℝ)+1)*(1.23*W) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    have h615 : (615:ℝ) ≤ K := by linarith only [hv,hK]
    nlinarith only [hu, mul_le_mul_of_nonneg_right h615 hwp.le]
  · linarith only [large80 hv,he,hw]
  · have ha : ((H:ℝ)-1)*(1.232*W) ≤ 1.208*w := by
      nlinarith only [he,mul_le_mul hH' hW' hwp.le (by positivity),hwp,sq_nonneg v]
    linarith only [mul_le_mul_of_nonneg_right ha hL.le,hbudget,large80 hv,he,hw]
  · linarith only [mul_le_mul_of_nonneg_right hD (mul_nonneg (by positivity : 0≤w) hL.le),
      hbudget,large80 hv,he,hw]
  · have ha : (H:ℝ)/w ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hH',hv,he]
    have hb : 0.631*D/(1.23*(W:ℝ)) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hv,hW,hD]
    linarith only [ha,hb]
  · have gap := gap80 hv hW hW' hhp.le hH' hd.le hD hg
    rw [he] at gap
    exact gap

theorem growth80 {p q a b c d t u r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (he : w*log p=(t:ℝ)*log 3) (hw : 1296 ≤ w) :
    target80 (√w)*log p < (u:ℝ)*log q ∧ target80 (√w) + 0.98*w < d := by
  obtain ⟨z,_,htw,hz,_⟩ := window77 h hpmin hca
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega))
  have hz' : w=z := mul_right_cancel₀ hpl.ne' (he.trans hz.symm)
  rw [←hz'] at htw
  have hL : 1 ≤ 1 + target80 (√w)/w := by
    apply le_add_of_nonneg_right
    unfold target80
    positivity
  have H := forced80 h hpmin hca (by positivity) he hL (plan80 hw htw)
  rw [add_sub_cancel_left,div_mul_cancel₀ _ (by positivity : w ≠ 0)] at H
  exact H

end Stage80

#print axioms Stage80.large80
#print axioms Stage80.plan80
#print axioms Stage80.growth80
