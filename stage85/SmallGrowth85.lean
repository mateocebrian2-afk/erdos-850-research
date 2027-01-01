import Parametros23
import Transfer80

namespace Stage85
open Real Cubic850 Stage80
set_option maxHeartbeats 1500000

/-- The normalized ternary lower bound from stage 80 is stronger
    than the archived 0.6 W² in the large plan. -/
theorem reuse85 {t : ℕ} {w : ℝ} (hw : 6250 ≤ w) (ht : 1.4*w ≤ t) :
    feasible80 t w (32*w^3) := by
  obtain ⟨W,H,K,r,R,D,k,F,P⟩ := grande23 hw ht
  refine ⟨W,H,K,r,R,D,k,F,P.hw,P.hw2,P.hh,P.hk,P.hK,P.hr,P.hr',P.hlo,P.hhi,
    P.hd,P.hf,P.hf₁,P.hf₂,P.hnodes,P.hgap.trans_le ?_⟩
  have hw50 : 50 ≤ (W:ℝ) := by exact_mod_cast P.hw50
  have hW : 0 ≤ (W:ℝ) := by positivity
  have hrw : 0 ≤ r-(W:ℝ) := sub_nonneg.mpr P.hr
  have hk : 2*(W:ℝ)/k ≤ 0.02*W := by
    apply (div_le_iff₀ (by linarith only [P.hk100] : 0<k)).mpr
    linarith only [mul_le_mul_of_nonneg_left P.hk100 hW]
  have hs : 0 ≤ (r-W)*((W:ℝ)-9/26*(r+W)) :=
    mul_nonneg hrw (by linarith only [hW,P.hr'])
  unfold lower80
  linarith only [hs,hk,mul_le_mul_of_nonneg_right hw50 hW,hW]

private theorem expPoly85 {L : ℝ} (h : 35 ≤ L) : 105000*L^4 < exp L := by
  have hbase : (2.7:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have h35 : (2.7:ℝ)^35 ≤ exp 35 := by
    simpa using pow_le_pow_left₀ (by norm_num) hbase 35
  have ht : L/35 ≤ exp ((L-35)/4) := by
    linarith only [Real.add_one_le_exp ((L-35)/4),h]
  have hp : 0<L := by linarith only [h]
  have hmul := mul_le_mul h35 (pow_le_pow_left₀ (by positivity) ht 4) (by positivity) (exp_pos _).le
  rw [←Real.exp_nat_mul,←Real.exp_add] at hmul
  push_cast at hmul
  rw [show (35:ℝ)+4*((L-35)/4)=L by ring] at hmul
  linarith only [hmul,show 0<L^4 by positivity]

/-- At small P the binary upper bound forces d to be at most quadratic in w. -/
theorem smallQuadratic85 {P w d t : ℝ} (hp : 1≤P) (hp' : P≤40)
    (hw : 1260 ≤ w) (ht : t≤35*w) (hd : 0<d)
    (h : d < 75*(max 29 (log (d*P)))^2*t) : d < 2625*w^2 := by
  have hw0 : 0<w := by linarith only [hw]
  let L := max 29 (log (d*P))
  have hd' : d < 2625*L^2*w := by
    change d < 75*L^2*t at h
    linarith only [h,mul_le_mul_of_nonneg_left ht (sq_nonneg L)]
  rcases le_or_gt (L^2) w with hle|hgt
  · linarith only [hd',mul_le_mul_of_nonneg_right hle hw0.le]
  have hL : 35 ≤ L := by
    have := le_max_left (29:ℝ) (log (d*P))
    change 29≤L at this
    by_contra! hsmall
    have hh := pow_le_pow_left₀ (show 0≤L by linarith only [this]) hsmall.le 2
    linarith only [hw,hgt,hh]
  have hlog : L = log (d*P) := max_eq_right (by
    rcases le_total 29 (log (d*P)) with hh|hh
    · exact hh
    · unfold L at hL; rw [max_eq_left hh] at hL; linarith only [hL])
  have he : exp L = d*P := by
    rw [hlog,exp_log (mul_pos hd (by linarith only [hp]))]
  have he' := expPoly85 hL
  rw [he] at he'
  linarith only [he',mul_le_mul_of_nonneg_left hp' hd.le,hd',
    mul_le_mul_of_nonneg_left hgt.le (sq_nonneg L)]

end Stage85
#print axioms Stage85.reuse85
#print axioms Stage85.smallQuadratic85

