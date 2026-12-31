import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import InversePair64
namespace Stage64
open Real
set_option maxHeartbeats 0

/-- Conservative, exact comparison with the prior stage 62 logarithmic
    cap. It does not evaluate log numerically or introduce an axiom. -/
theorem capThreshold64 (u : ℝ) (hu : 300000000000≤u) :
    700000000000+26200000000*log u<6*u := by
  have hup : 0<u := by linarith
  have hC : (0:ℝ)<300000000000 := by norm_num
  have hz : 0<u/300000000000 := by positivity
  have H := log_le_sub_one_of_pos hz
  rw [Real.log_div hup.ne' hC.ne'] at H
  have hlog := log_le_log hC (show (300000000000:ℝ)≤2^39 by norm_num)
  rw [Real.log_pow] at hlog
  have H2 := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  norm_num at H2
  norm_num at hlog
  linarith only [H,hlog,H2,hu]

/-- At sufficiently large u, the coefficient 2^a fits inside even a
    smaller modulus than the guaranteed depth p^((u+1)b). -/
theorem fitCoefficient64 (p a b u : Nat) (hp : 1<p) (hb : 6≤b)
    (hu : 300000000000≤u)
    (hcap : (a:ℝ)*log 2/log p+b<700000000000+26200000000*log (u:ℝ)) :
    2^a<p^(u*b) := by
  have hpR : (1:ℝ)<p := by exact_mod_cast hp
  have hpl := log_pos hpR
  have H := hcap.trans (capThreshold64 u (by exact_mod_cast hu))
  have hbR : (6:ℝ)≤b := by exact_mod_cast hb
  have hU : (a:ℝ)*log 2/log p<(u:ℝ)*(b:ℝ) := by
    have H1 := mul_le_mul_of_nonneg_left hbR (show (0:ℝ)≤u by positivity)
    linarith only [H,H1,show (0:ℝ)≤b by positivity]
  have hA := mul_lt_mul_of_pos_right hU hpl
  rw [div_mul_cancel₀ _ hpl.ne'] at hA
  have Hlog : log ((2:ℝ)^a)<log ((p:ℝ)^(u*b)) := by
    rw [Real.log_pow,Real.log_pow,Nat.cast_mul]
    exact hA
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp Hlog

/-- In the large-u region a high pair cannot coexist with the height
    estimate: the required spacing exceeds the height of the second a. -/
theorem highCapImpossible64 (p a1 a2 b d1 d2 u : Nat) (hp : 1<p)
    (hb : 6≤b) (ha : a1<a2) (hu : 300000000000≤u)
    (hbd1 : (u+2)*b<d1) (hbd2 : (u+2)*b<d2)
    (hcap : (a2:ℝ)*log 2/log p+b<700000000000+26200000000*log (u:ℝ))
    (h : 2^(a2-a1) ≡ 1 [MOD p^(min d1 d2-b)]) : False := by
  have H1 := highNumericalGap64 p a1 a2 b d1 d2 u hp ha hbd1 hbd2 h
  have H2 := fitCoefficient64 p a2 b u hp hb hu hcap
  have H3 : 2^(a2-a1)≤2^a2 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have he : u*b≤(u+1)*b := Nat.mul_le_mul_right _ (by omega)
  have H4 := Nat.pow_le_pow_right (by omega : 0<p) he
  omega

#print axioms Stage64.capThreshold64
#print axioms Stage64.fitCoefficient64
#print axioms Stage64.highCapImpossible64
end Stage64
