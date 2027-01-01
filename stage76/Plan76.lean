import Bounds76
import RationalPlan75

namespace Stage76
open Cubic850 Real
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200

/- The rational test from stage 75, with the new normalized lower bound. -/
/-- Every hypothesis on numerical data is rational, except the real
    interval of w and its relation to t. Square roots and logarithms
    are bounded inside Lean, not by unverified floating point output. -/
theorem rationalPlan76 (t W H k lo hi mf mk : Nat)
    (w L R D A Z G F : ℝ)
    (hW : 2≤W) (hH : 0<H) (hk : 0<k) (hF : 1≤F) (hlo : 0<lo)
    (hw : (lo:ℝ)≤w) (hwhi : w≤hi) (ht : 31*w≤t)
    (hL : 1≤L) (hR : (W:ℝ)≤R) (hR' : R≤4/3*(W:ℝ))
    (hstep : (W:ℝ)-1≤(R-W)*k)
    (hK : W*k≤31*lo)
    (hD : (W:ℝ)/H+(W:ℝ)/k≤D)
    (hF1 : ((H:ℝ)-1)*R*L≤4*0.630*F)
    (hF2 : (hi:ℝ)*D*L≤4*F)
    (hnodes : (H:ℝ)/lo+0.631*D/W≤1)
    (hA0 : 0≤A) (hA : ((H:ℝ)^2-1)*R^2≤(A*lo)^2)
    (hZ : 0≤Z) (hZsq : A^2+(0.631*D)^2≤Z^2)
    (hG : 0≤G) (hGsq : (W:ℝ)*((W:ℝ)^2-1)*H*D≤G^2)
    (hfLog : F^128≤2^mf) (hkLog : (2*(W:ℝ)*k)^128≤2^mk)
    (hgap : G/12*(A+0.631*D+Z) +
      (W:ℝ)/2*(((mf:ℝ)*0.694/128+1.5)/1.098+
        2*((mk:ℝ)*0.694/128)/((k:ℝ)*1.098)) < (5/8)*(W:ℝ)^2-W-W/k) :
    feasible76 t w L := by
  have hW0 : 0<(W:ℝ) := by exact_mod_cast (show 0<W by omega)
  have hH0 : 0<(H:ℝ) := by exact_mod_cast hH
  have hk0 : 0<(k:ℝ) := by exact_mod_cast hk
  have hlo0 : 0<(lo:ℝ) := by exact_mod_cast hlo
  have hw0 : 0<w := lt_of_lt_of_le hlo0 hw
  have hR0 : 0<R := lt_of_lt_of_le hW0 hR
  have hD0 : 0<D := lt_of_lt_of_le (by positivity) hD
  let ar := √((H:ℝ)^2-1)*R/w
  have har0 : 0≤ar := by unfold ar; positivity
  have har : ar≤A := by
    unfold ar
    apply (div_le_iff₀ hw0).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left hw hA0)
    have h₁ : 1≤(H:ℝ) := by exact_mod_cast (show 1≤H by omega)
    have h₂ : (√((H:ℝ)^2-1)*R)^2≤(A*lo)^2 := by
      rw [mul_pow,Real.sq_sqrt (by nlinarith : 0≤(H:ℝ)^2-1)]
      exact hA
    nlinarith only [h₂,mul_nonneg hA0 hlo0.le]
  have hz : √(ar^2+(0.631*D)^2)≤Z := (sqrt_le_left hZ).mpr
    (by nlinarith only [hZsq,mul_nonneg har0 (sub_nonneg.mpr har),mul_nonneg hA0 (sub_nonneg.mpr har)])
  have hg : √((W:ℝ)*((W:ℝ)^2-1)*H*D)≤G := (sqrt_le_left hG).mpr hGsq
  have hfirst := mul_le_mul (div_le_div_of_nonneg_right hg (by norm_num : (0:ℝ)≤12))
    (show ar+0.631*D+√(ar^2+(0.631*D)^2)≤A+0.631*D+Z by linarith only [har,hz])
    (by positivity) (by positivity)
  have hfLog' := Stage75.logPow75 F mf (by linarith only [hF]) hfLog
  have hkLog' := Stage75.logPow75 (2*(W:ℝ)*k) mk (by positivity) hkLog
  have hgap' : upper21 W H w R D k F < lower76 W W k := by
    unfold upper21 lower76
    dsimp only
    change √((W:ℝ)*((W:ℝ)^2-1)*H*D)/12*(ar+0.631*D+√(ar^2+(0.631*D)^2))+
      (W:ℝ)/2*((log F+1.5)/1.098+2*log (2*W*k)/((k:ℝ)*1.098)) < (5/8)*(W:ℝ)^2-W-W/k
    have H2 : (W:ℝ)/2*((log F+1.5)/1.098+2*log (2*W*k)/((k:ℝ)*1.098))≤
      (W:ℝ)/2*(((mf:ℝ)*0.694/128+1.5)/1.098+2*((mk:ℝ)*0.694/128)/((k:ℝ)*1.098)) := by
      gcongr
    linarith only [hfirst,H2,hgap]
  let K := t/W
  have hKt : W*k≤t := by
    have HH : (W:ℝ)*k≤31*(lo:ℝ) := by exact_mod_cast hK
    exact_mod_cast (show (W:ℝ)*k≤(t:ℝ) by linarith only [HH,hw,ht])
  have hKk : k≤K := (Nat.le_div_iff_mul_le (by omega : 0<W)).mpr (by simpa [mul_comm] using hKt)
  have hKreal : (k:ℝ)≤K := by exact_mod_cast hKk
  have hstep1 : W*K≤t := by unfold K; exact Nat.mul_div_le t W
  have hstep2 : t<W*K+W := by
    have H := Nat.mod_add_div t W
    have H' := Nat.mod_lt t (by omega : 0<W)
    change t%W+W*K=t at H
    omega
  have hstepR : (t:ℝ)≤(W:ℝ)*K+W-1 := by
    have H : (t:ℝ)+1≤(W:ℝ)*K+W := by exact_mod_cast (show t+1≤W*K+W by omega)
    linarith only [H]
  refine ⟨W,H,K,W,R,D,k,F,?_⟩
  constructor
  · omega
  · exact hW
  · exact hH
  · exact_mod_cast (show 1≤k by omega)
  · exact hKreal
  · rfl
  · exact le_trans hR hR'
  · exact_mod_cast hstep1
  · have H := mul_le_mul_of_nonneg_left hKreal (sub_nonneg.mpr hR)
    nlinarith only [hstepR,hstep,H]
  · exact hD
  · exact hF
  · exact hF1
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwhi hD0.le) (by linarith : 0≤L)).trans hF2
  · exact (add_le_add_right (div_le_div_of_nonneg_left hH0.le hlo0 hw) _).trans hnodes
  · exact hgap'

/-- A single plan covers the entire 89 to 150 interval at L=119/89. -/
theorem plan76 (t : ℕ) (w : ℝ) (hw : 89≤w) (hw' : w≤150) (htw : 31*w≤t) :
    feasible76 t w (119/89) := by
  refine rationalPlan76 t 12 8 229 89 150 805 1591 w (119/89)
    12.05 1.553 1.075 1.455 146.013 78
    ?_ ?_ ?_ ?_ ?_ hw hw' htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

end Stage76
#print axioms Stage76.rationalPlan76
#print axioms Stage76.plan76
