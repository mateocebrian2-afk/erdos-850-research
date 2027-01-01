import Growth78
namespace Stage79
open Real

/-- The eighth-degree height cost in log d is smaller than d, uniformly
    in the range log d ≥ 34.5. -/
theorem envelope79 {x : ℝ} (hx : 34.5 ≤ x) :
    25*(1.12*x)^2*(1.6*x^3)*(1.6*x^3) < exp x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hbase : x/34 ≤ exp ((x-34)/8) := by
    linarith only [hx,Real.add_one_le_exp ((x-34)/8)]
  have he : (2.7:ℝ)^34*(x/34)^8 ≤ exp x := by
    have he1 : (2.7:ℝ) ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
    have H := mul_le_mul (pow_le_pow_left₀ (by norm_num) he1 34)
      (pow_le_pow_left₀ (by positivity) hbase 8) (by positivity) (by positivity)
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add] at H
    push_cast at H
    rwa [show (34:ℝ)*1+8*((x-34)/8)=x by ring] at H
  linarith only [he,show 0<x^8 by positivity]

end Stage79
#print axioms Stage79.envelope79
