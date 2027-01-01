import SmScalar90
import SmCut89

namespace Stage90
open Cubic850 Real Stage89
set_option maxHeartbeats 2400000

/-- At log p ≥ 15 the earlier rectangular test implies b u < 10 w for
    every u ≥ 30. This starts the depth argument for signed rectangles. -/
theorem smTen90 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32) (hp15 : 15 ≤ log p) (hu : 30 ≤ u) :
    (b:ℝ)*u < 10*((t:ℝ)*log 3/log p) := by
  obtain ⟨_,_,hdp,_,_⟩ := smInput89 h hca hmax
  obtain ⟨hbd,hdx,hy,hx,heq,hX,hY⟩ := smInputs89 h hca hdp
  have hd0 : 5 ≤ d := h.2.2.2.2.2.2.2.2.1
  have hlog : log d ≤ 2*log p := by
    have hpow : d ≤ 2^43 := (smCut89 h hca hmax).2.2.1.le.trans (by decide)
    have hh := log_le_log (show (0:ℝ)<d by exact_mod_cast (show 0<d by omega))
      (show (d:ℝ)≤2^43 by exact_mod_cast hpow)
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith only [hh,log_two_lt_d9,hp15]
  obtain ⟨hp,_,_,_,_,_,h6,hb,_⟩ := h
  have hb6 := Nat.le_of_dvd hb h6
  have hB : (6:ℝ)≤b := by exact_mod_cast hb6
  have hU : (30:ℝ)≤u := by exact_mod_cast hu
  by_contra! hbad
  have hp0 : 0 < log p := by linarith only [hp15]
  have hLw : (t:ℝ)*log 3 ≤ 0.1*b*u*log p := by
    have hh := mul_le_mul_of_nonneg_right hbad hp0.le
    rw [mul_assoc,div_mul_cancel₀ _ hp0.ne'] at hh
    linarith only [hh]
  let s := 2*((u+1)/3)
  have hs : 2≤s := by unfold s; omega
  have hsu : s<u := by unfold s; omega
  have h₁ : 2*u ≤ 3*s+2 := by unfold s; omega
  have h₂ : 3*s ≤ 2*u+2 := by unfold s; omega
  have h1 : 2/3*(u:ℝ)-1 ≤ s := by
    linarith only [show 2*(u:ℝ) ≤ 3*s+2 by exact_mod_cast h₁]
  have h2 : (s:ℝ) ≤ 2/3*(u:ℝ)+1 := by
    linarith only [show 3*(s:ℝ) ≤ 2*u+2 by exact_mod_cast h₂]
  have hu0 : (0:ℝ)≤u := by positivity
  have hsq : ((s:ℝ)-2/3*u)^2≤1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have he := mul_le_mul_of_nonneg_right h1 hu0
  have hQ : (u:ℝ)*(u+1)+(s:ℝ)^2 ≤ 3*u*(s:ℝ) ∧
      0.008*(s*((u:ℝ)+1)+(s:ℝ)^2) + (1/3)*((u:ℝ)-s)*(u+1) +
        ((s:ℝ)-1)*s + 0.1*u*(u+1) < (u:ℝ)*s := by
    constructor
    · linarith only [hU,he,hsq,mul_le_mul_of_nonneg_right hU hu0]
    · linarith only [hU,h1,he,hsq,sq_nonneg (u:ℝ),mul_le_mul_of_nonneg_right h2 hu0]
  have hC : 0.694 ≤ 0.008*b*log p := by
    linarith only [mul_le_mul hB hp15 (by norm_num) (by positivity)]
  obtain ⟨hs',hsu',hdepth,hK,hsum⟩ := smBound90 u b d s _ _ _ 0.008 (1/3) 0.1
    (by omega) hb6 hs hsu hbd hp15 hX (hY.trans hLw) hlog
    (by norm_num) (by norm_num) (by norm_num) hC (by linarith only [hB]) hQ
  exact Stage79.obstruction79 p b d u _ _ _ _ hp hb hs' (even_two_mul _) hsu' hdepth
    (hK.trans hdx) hy hx heq hsum

end Stage90
#print axioms Stage90.smTen90
