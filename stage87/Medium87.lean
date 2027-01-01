import Lower87

namespace Stage87
open Real Cubic850 Stage80
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 8000

/-- Two exact ternary plans cover the interval below the large-height cutoff. -/
theorem mediumPlan87 (t : ℕ) (w : ℝ) (hw : 160 ≤ w) (htop : w ≤ 266) (htw : 9*w ≤ t) :
    feasible80 t w 14 := by
  rcases le_total w 200 with h|h200
  · refine rationalPlan80 t 14 10 85 160 200 1293 1436 9 w 14
      (847/50) (171393/10000) (156471/100000) (13323/12500) (18161/12500) (20667991/100000) (1095297/1000)
      ?_ ?_ ?_ ?_ ?_ hw h htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num
  refine rationalPlan80 t 16 11 92 200 266 1353 1476 9 w 14
    (488/25) (986609/50000) (81423/50000) (54039/50000) (14913/10000) (27034291/100000) (1516097/1000)
    ?_ ?_ ?_ ?_ ?_ h200 htop htw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num

theorem medium87 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hdb : d≤b)
    (hw : 160 * Real.log p ≤ (t:ℝ)*Real.log 3)
    (hu : (t:ℝ)*Real.log 3 < 266 * Real.log p) :
    (p^d)^23 ≤ 2^c := by
  have hL := half87 H hdb
  have H' := H
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu3,ho,ht,hx,hy⟩ := H'
  let w := (t:ℝ)*log 3/log p
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have h3p : 0 < log 3 := by positivity
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hw' : 160 ≤ w := (le_div_iff₀ hpl).mpr hw
  have hu' : w < 266 := (div_lt_iff₀ hpl).mpr hu
  have hw0 : 0<w := by linarith only [hw']
  have h40 := floor87 H (by linarith only [hu'] : w < 6250) he
  have h9 := log_le_log (by norm_num : (0:ℝ)<3^9)
    (by exact_mod_cast ((by decide : (3:ℕ)^9 ≤ 40000).trans h40) : (3:ℝ)^9 ≤ p)
  rw [Real.log_pow] at h9
  push_cast at h9
  have h9t : 9*w ≤ t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left h9 hw0.le]
  have hYlow : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p := by
    have hqu : 3≤q^u := (show 3≤q by omega).trans
      (by simpa using Nat.pow_le_pow_right hq.pos (by omega : 1≤u))
    have hh := Nat.mul_le_mul_left (3^t) hqu
    rw [←hy] at hh
    have ht' : 0<(3:Nat)^t := by positivity
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast (show 3^t<2^c*p^d by omega))
  have hbig := noPlan80 H hw0 he hYlow (by norm_num : (1:ℝ)≤14)
    (mediumPlan87 t w hw' hu'.le h9t)
  have hg : ((p:ℝ)^d)^23 ≤ 2^c := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith only [hL,hbig,hw,hpl]
  exact_mod_cast hg

/-- The order bound at exponent t recovers d extra powers of p. -/
theorem enhancedGrowth87 {p q b d c t : ℕ} (hp : 0 < p)
    (hhalf : 2*(d:ℝ)*log p ≤ (t:ℝ)*log 3)
    (hpq : p^b < q) (hy : 2^c*p^d+1=3^t*q^3) :
    p^(3*b+d) ≤ 2^c := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have h3 : p^(2*d) ≤ 3^t := by
    have H : (p:ℝ)^(2*d) ≤ 3^t := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow]
      push_cast
      exact hhalf
    exact_mod_cast H
  have hl : p^(2*d+3*b) < 3^t*q^3 := by
    rw [pow_add,mul_comm 3 b, pow_mul p b 3]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h3)
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq (by decide : 3 ≠ 0)) (by positivity))
  rw [←hy] at hl
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < p^d)
  rw [←pow_add,show 3*b+d+d=2*d+3*b by omega]
  omega

end Stage87
#print axioms Stage87.mediumPlan87
#print axioms Stage87.medium87
#print axioms Stage87.enhancedGrowth87
