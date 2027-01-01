import Relation85
namespace Stage86
open Stage85 Real
variable {p d M E T : ℕ}

/-- The size estimates used when one short-relation coefficient
    vanishes and when neither vanishes. -/
theorem ratios86 (H : Narrow85 p d M E T) :
    (E:ℝ) ≤ 1.46*M*log p ∧ (T:ℝ) ≤ 0.00001*M*log p ∧
    ((E:ℝ)+T)*log 2 ≤ 1.02*M*log p ∧ (T:ℝ)*log 3 ≤ 0.01*M*log p := by
  have hp : 0<log p := by linarith only [H.hpL]
  have hm := mul_le_mul_of_nonneg_right H.mlo hp.le
  have hM : 0≤(M:ℝ)*log p := by positivity
  have ht : (T:ℝ) ≤ 0.00001*M*log p := by
    have hu : (600:ℝ)*(1000*(⌈log d⌉₊:ℝ))^2 < M := by exact_mod_cast relationScale85 H
    have hc : log d ≤ (⌈log d⌉₊:ℝ) := Nat.le_ceil _
    have hl := H.lower
    have hc' : (log d+4)^2 ≤ (2*(⌈log d⌉₊:ℝ))^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hh : (log d+4)^2 ≤ 0.00001*M := by
      linarith only [hu,hc',sq_nonneg (⌈log d⌉₊:ℝ)]
    exact H.tb.trans (mul_le_mul_of_nonneg_right hh hp.le)
  have he : (E:ℝ) ≤ 1.46*M*log p := by
    have h2 : (0.693:ℝ)≤log 2 := by linarith only [log_two_gt_d9]
    linarith only [hm,H.eb,hM,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) E)]
  refine ⟨he,ht,?_,?_⟩
  · have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [hm,H.eb,hM,ht,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) T)]
  · have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    linarith only [ht,hM,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) T)]

end Stage86
#print axioms Stage86.ratios86
