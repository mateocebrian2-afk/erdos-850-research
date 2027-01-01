import Bounds82
import RationalPlan75

namespace Stage82
open Cubic850 Real
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200

/- Adapt the rational test from stages 75 and 80 to the shifted Newton family and the shear. -/
/-- Every hypothesis on numerical data is rational, except the real
    interval of w and its relation to t. Square roots and logarithms
    are bounded inside Lean, not by unverified floating point output. -/
theorem rationalPlan82 (t W H k lo hi mf mk v : Nat)
    (w L r R D A Z G F : ℝ)
    (hW : 2≤W) (hH : 0<H) (hk : 0<k) (hF : 1≤F) (hlo : 0<lo)
    (hw : (lo:ℝ)≤w) (hwhi : w≤hi) (ht : (v:ℝ)*w≤t)
    (hL : 1≤L) (hr : (W:ℝ)≤2*r) (hrR : r≤R) (hR' : R≤4/3*(W:ℝ))
    (hstep : r≤(R-r)*k)
    (hK : r*k≤(v:ℝ)*(lo:ℝ))
    (hD : (W:ℝ)/H+(W:ℝ)/k≤D)
    (hF1 : ((H:ℝ)-1)*R*L≤4*0.630*F)
    (hF2 : (hi:ℝ)*D*L+((H:ℝ)-1)*R*L/1.26≤4*F)
    (hnodes : (H:ℝ)/lo+0.631*D/r≤1)
    (hA0 : 0≤A) (hA : ((H:ℝ)^2-1)*R^2≤(A*lo)^2)
    (hZ : 0≤Z) (hZsq : (0.521*A)^2+(0.631*D)^2≤Z^2)
    (hG : 0≤G) (hGsq : (W:ℝ)*((W:ℝ)^2-1)*H*D≤G^2)
    (hfLog : F^128≤2^mf) (hkLog : (2*(W:ℝ)*k)^128≤2^mk)
    (hgap : G/12*(A+2*Z) +
      (W:ℝ)/2*(((mf:ℝ)*0.694/128+1.5)/1.098+
        2*((mk:ℝ)*0.694/128)/((k:ℝ)*1.098)) < (W:ℝ)*((13/9*(W:ℝ)+r)/2) -
         (9/26)*(((13/9*(W:ℝ)+r)/2)^2 + ((13/9*(W:ℝ)+r)/2-r)^2) - (3/2)*W - 2*W/k) :
    feasible82 t w L := by
  have hW0 : 0<(W:ℝ) := by exact_mod_cast (show 0<W by omega)
  have hH0 : 0<(H:ℝ) := by exact_mod_cast hH
  have hk0 : 0<(k:ℝ) := by exact_mod_cast hk
  have hlo0 : 0<(lo:ℝ) := by exact_mod_cast hlo
  have hw0 : 0<w := lt_of_lt_of_le hlo0 hw
  have hr0 : 0<r := by linarith only [hW0,hr]
  have hR0 : 0<R := lt_of_lt_of_le hr0 hrR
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
  have hz : √((0.521*ar)^2+(0.631*D)^2)≤Z := (sqrt_le_left hZ).mpr
    (by nlinarith only [hZsq,mul_nonneg har0 (sub_nonneg.mpr har),mul_nonneg hA0 (sub_nonneg.mpr har)])
  have hg : √((W:ℝ)*((W:ℝ)^2-1)*H*D)≤G := (sqrt_le_left hG).mpr hGsq
  have hfirst := mul_le_mul (div_le_div_of_nonneg_right hg (by norm_num : (0:ℝ)≤12))
    (show ar+2*√((0.521*ar)^2+(0.631*D)^2)≤A+2*Z by linarith only [har,hz])
    (by positivity) (by positivity)
  have hfLog' := Stage75.logPow75 F mf (by linarith only [hF]) hfLog
  have hkLog' := Stage75.logPow75 (2*(W:ℝ)*k) mk (by positivity) hkLog
  have hgap' : upper82 W H w R D k F < lower82 W r k := by
    unfold upper82 lower82
    dsimp only
    change √((W:ℝ)*((W:ℝ)^2-1)*H*D)/12*(ar+2*√((0.521*ar)^2+(0.631*D)^2))+
      (W:ℝ)/2*((log F+1.5)/1.098+2*log (2*W*k)/((k:ℝ)*1.098)) < (W:ℝ)*((13/9*(W:ℝ)+r)/2) -
         (9/26)*(((13/9*(W:ℝ)+r)/2)^2 + ((13/9*(W:ℝ)+r)/2-r)^2) - (3/2)*W - 2*W/k
    have H2 : (W:ℝ)/2*((log F+1.5)/1.098+2*log (2*W*k)/((k:ℝ)*1.098))≤
      (W:ℝ)/2*(((mf:ℝ)*0.694/128+1.5)/1.098+2*((mk:ℝ)*0.694/128)/((k:ℝ)*1.098)) := by
      gcongr
    exact (add_le_add hfirst H2).trans_lt hgap
  let K := ⌊(t:ℝ)/r⌋₊
  have hKk : k≤K := by
    apply Nat.le_floor
    apply (le_div_iff₀ hr0).mpr
    linarith only [hK,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg v),ht]
  have hKreal : (k:ℝ)≤K := by exact_mod_cast hKk
  have hstep1 : r*K≤(t:ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ hr0).mp (Nat.floor_le (by positivity))
  have hstep2 : (t:ℝ)<((K:ℝ)+1)*r :=
    (div_lt_iff₀ hr0).mp (Nat.lt_floor_add_one ((t:ℝ)/r))
  refine ⟨W,H,K,r,R,D,k,F,?_⟩
  constructor
  · omega
  · exact hW
  · exact hH
  · exact_mod_cast (show 1≤k by omega)
  · exact hKreal
  · exact hr
  · exact le_trans hrR hR'
  · exact hstep1
  · have H := mul_le_mul_of_nonneg_left hKreal (sub_nonneg.mpr hrR)
    linarith only [hstep2,hstep,H]
  · exact hD
  · exact hF
  · exact hF1
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hwhi hD0.le) (by linarith : 0≤L)) _).trans hF2
  · exact (add_le_add_right (div_le_div_of_nonneg_left hH0.le hlo0 hw) _).trans hnodes
  · exact hgap'

end Stage82
#print axioms Stage82.rationalPlan82
