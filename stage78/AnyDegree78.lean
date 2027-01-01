import Upper78
namespace Stage78
open Real Cubic850
set_option maxHeartbeats 2000000

/-- Upper bounds uniform in u use a tangent at d/u = 360 billion. -/
theorem variableAnchor78 :
    log ((407743/100000:ℝ)*360000000000) < 2802/100 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  rw [show (2802/100:ℝ)=28+2/100 by norm_num,Real.exp_add]
  have he : (271828/100000:ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have he28 : exp 28=(exp 1)^28 := by simp
  rw [he28]
  have h28 := pow_lt_pow_left₀ he (by norm_num) (by decide : (28:ℕ)≠0)
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right h28 (exp_pos _))
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2/100)) (by norm_num))
  norm_num

theorem solveVariable78 {z x y : ℝ} (hz : 0≤z) (hy : 0<y)
    (hyx : y < 10000 + (1+1/1000000000)*x)
    (hx : x < z + 12870800000*(z + log ((407743/100000)*y))) :
    x < 361000000000 + 13350000000*z ∧ y < 361000000000 + 13350000000*z := by
  have hdiv : 0<y/360000000000 := by positivity
  have hh := log_le_sub_one_of_pos hdiv
  have hlog : log ((407743/100000)*y) =
      log ((407743/100000:ℝ)*360000000000) + log (y/360000000000) := by
    rw [← Real.log_mul (by norm_num) hdiv.ne']
    congr 1
    ring
  constructor <;> linarith only [hx,hyx,hz,hh,hlog,variableAnchor78]

/-- Matveev is the only external theorem supplied as input.
    Neither u < p nor t < 2p is an input. -/
theorem anyDegree78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : MatveevQThree78) :
    heightX78 p a b < 361000000000 + 13350000000*log u ∧
    (d:ℝ) < (u:ℝ)*(361000000000 + 13350000000*log u) := by
  have h₁ := rawLogarithmicUpper78 h hpmin hca hm
  have h₂ := degreeByHeight78 h hpmin hca
  obtain ⟨_,_,_,_,_,_,_,_,hd,_,hu,_⟩ := h
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hu1 : (1:ℝ)<u := by exact_mod_cast (show 1<u by omega)
  have hu0 : (0:ℝ)<u := by positivity
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hpl : 1 < log p := (lt_log_iff_exp_lt hp0).mpr
    (by linarith only [exp_one_lt_d9,show (970000000000000:ℝ)<p by exact_mod_cast hpmin])
  have hul := log_pos hu1
  have hul' : log u/log p ≤ log u := div_le_self hul.le hpl.le
  let y : ℝ := d/(u:ℝ)
  have hy : 0<y := by unfold y; positivity
  have hyx : y < 10000 + (1+1/1000000000)*heightX78 p a b := by
    apply (div_lt_iff₀ hu0).mpr
    linarith only [h₂,hu1]
  have hlog : log ((407743/100000)*(d:ℝ)) = log u + log ((407743/100000)*y) := by
    rw [←Real.log_mul hu0.ne' (by positivity)]
    congr 1
    unfold y
    field_simp
  have hx : heightX78 p a b < log u + 12870800000*(log u + log ((407743/100000)*y)) := by
    linarith only [h₁,hul',hlog]
  obtain ⟨hX,hD⟩ := solveVariable78 hul.le hy hyx hx
  exact ⟨hX,by rw [mul_comm]; exact (div_lt_iff₀ hu0).mp hD⟩

end Stage78
#print axioms Stage78.anyDegree78
