import FinalTest79

namespace Stage79
open Real
set_option maxHeartbeats 2400000

/-- At b ≥ 500 the even width nearest u/2 suffices for factor 4.014.
    On a tie we round upward, so the downward error is at most 1/2. -/
theorem broad79 (u b d : ℕ) (X Y P : ℝ) (hu : 9≤u) (hb : 500≤b)
    (hd : (u+2)*b < d) (hp : 34.5 ≤ P) (hx : (u:ℝ)*X ≤ d*P)
    (hy : 4.014*Y ≤ b*(u:ℝ)*P) (hdp : Real.log d ≤ 0.83*P) :
    let r := 2*((u+2)/4)
    let m := ((d+b-1)/b)/r
    let K := u*m+r-1
    2≤r ∧ r<u ∧ d ≤ (r*(m+1)-1)*b ∧ K<d ∧
      (K:ℝ)*Real.log 2 + (((u-r)*m:ℕ):ℝ)*Real.log K + ((r-1:ℕ):ℝ)*X + (m:ℝ)*Y < d*P := by
  intro r
  have hr : 2≤r := by unfold r; omega
  have hru : r<u := by unfold r; omega
  have h₁ : u ≤ 2*r+1 := by unfold r; omega
  have h₂ : 2*r ≤ u+2 := by unfold r; omega
  have h1 : 0.5*(u:ℝ)-0.5 ≤ r := by
    linarith only [show (u:ℝ) ≤ 2*r+1 by exact_mod_cast h₁]
  have h2 : (r:ℝ) ≤ 0.5*(u:ℝ)+1 := by
    linarith only [show 2*(r:ℝ) ≤ u+2 by exact_mod_cast h₂]
  have hU : (9:ℝ)≤u := by exact_mod_cast hu
  have hB : (500:ℝ)≤b := by exact_mod_cast hb
  refine finalBound79 u b d r X Y P (0.694/17250) (0.83/500) (500/2007)
    hu (by omega) hr hru hd hp hx (by linarith only [hy]) hdp
    (by norm_num) (by norm_num) (by norm_num) ?_ (by linarith only [hB]) ?_
  · linarith only [mul_le_mul hB hp (by norm_num) (Nat.cast_nonneg b)]
  · have hu0 : (0:ℝ)≤u := by positivity
    have hsq : ((r:ℝ)-0.5*u)^2≤1 := by
      have hlow : 0.5*(u:ℝ)-1 ≤ r := by linarith only [h1]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr h2)]
    have he := mul_le_mul_of_nonneg_right h1 hu0
    constructor
    · linarith only [hU,he,hsq,mul_le_mul_of_nonneg_right hU hu0]
    · linarith only [hU,h1,he,hsq,sq_nonneg (u:ℝ),mul_le_mul_of_nonneg_right h2 hu0]

end Stage79

#print axioms Stage79.broad79
