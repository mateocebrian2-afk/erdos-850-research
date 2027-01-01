import SmallGrowth85
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Stage89
open Real
set_option maxHeartbeats 1500000

private theorem expPoly89 {L : ℝ} (h : 39 ≤ L) : 13000000000*L^4 < exp L := by
  have hbase : (2.7:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have h39 : (2.7:ℝ)^39 ≤ exp 39 := by
    simpa using pow_le_pow_left₀ (by norm_num) hbase 39
  have ht : L/39 ≤ exp ((L-39)/4) := by
    linarith only [Real.add_one_le_exp ((L-39)/4),h]
  have hp : 0<L := by linarith only [h]
  have hmul := mul_le_mul h39 (pow_le_pow_left₀ (by positivity) ht 4)
    (by positivity) (exp_pos _).le
  rw [←Real.exp_nat_mul,←Real.exp_add] at hmul
  push_cast at hmul
  rw [show (39:ℝ)+4*((L-39)/4)=L by ring] at hmul
  linarith only [hmul,show 0<L^4 by positivity]

private theorem largeLog89 {P d : ℝ} (hp : 1 ≤ P) (hP : P ≤ 36) (hd : 0 < d)
    (h : 39 ≤ max 29 (log (d*P))) :
    13000000000*(max 29 (log (d*P)))^4 < 36*d := by
  have hh : max 29 (log (d*P)) = log (d*P) := max_eq_right (by
    rcases le_total 29 (log (d*P)) with he|he
    · exact he
    · rw [max_eq_left he] at h; linarith only [h])
  have hg := expPoly89 h
  rw [hh,exp_log (mul_pos hd (by linarith only [hp]))] at hg
  rw [hh]
  linarith only [hg,mul_le_mul_of_nonneg_left hP hd.le]

/-- At small P the binary upper bound conflicts with the quartic plan for w ≥ 6250. -/
theorem smLarge89 {P d w : ℝ} (hp : 1 ≤ P) (hP : P ≤ 36) (hd : 0 < d)
    (hw : 6250 ≤ w) (hu : d < 12800*(max 29 (log (d*P)))^2*w^2)
    (hl : (32*w^3-1)*w < d) : False := by
  let L := max 29 (log (d*P))
  have h0 : 0 ≤ L := (by norm_num : (0:ℝ)≤29).trans (le_max_left _ _)
  have hw0 : 0 ≤ w := by linarith only [hw]
  change d < 12800*L^2*w^2 at hu
  rcases le_total w (21*L) with h|h
  · have hb := largeLog89 hp hP hd (show 39 ≤ L by linarith only [h,hw])
    change 13000000000*L^4 < 36*d at hb
    have hh := pow_le_pow_left₀ hw0 h 2
    linarith only [hb,hu,mul_le_mul_of_nonneg_left hh (sq_nonneg L),sq_nonneg (L^2)]
  · have hh := pow_le_pow_left₀ (by positivity) h 2
    have hc := one_le_pow₀ (show 1 ≤ w by linarith only [hw]) (n:=3)
    linarith only [hl,hu,mul_le_mul_of_nonneg_right hh (sq_nonneg w),
      mul_le_mul_of_nonneg_right hc hw0,hw0]

/-- Here T ≤ 200000 and u ≤ 100000 allow 25uT ≤ 5·10^11. -/
theorem smLog89 {P d : ℝ} (hp : 1 ≤ P) (hP : P ≤ 36) (hd : 0 < d)
    (hu : d < 500000000000*(max 29 (log (d*P)))^2) :
    max 29 (log (d*P)) < 39 := by
  by_contra! h
  have hh := largeLog89 hp hP hd h
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 39) h 2
  linarith only [hu,hh,mul_le_mul_of_nonneg_right h2 (sq_nonneg (max 29 (log (d*P)))),
    sq_nonneg (max 29 (log (d*P)))]

end Stage89
#print axioms Stage89.smLarge89
#print axioms Stage89.smLog89
