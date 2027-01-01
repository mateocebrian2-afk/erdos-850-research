import Lower87

namespace Stage89
open Real Cubic850 Stage80 Stage85 Stage87
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6500
variable {p q a b c d t u r : ℕ} {w L : ℝ}

/-- Ternary lower bound for the full height, normalized by log p. -/
theorem dirHeight89 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hw : 0 < w) (he : w*log p=(t:ℝ)*log 3) (hl : 1 ≤ L)
    (hf : feasible80 t w L) :
    L*w < log ((2:ℝ)^c*p^d+1)/log p := by
  obtain ⟨hp,hq,_,h11,_,_,_,_,_,_,hu,_,_,_,hy⟩ := id H
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have hlo : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p := by
    have hqu : 3≤q^u := (show 3≤q by omega).trans
      (by simpa using Nat.pow_le_pow_right hq.pos (by omega : 1≤u))
    have hh := Nat.mul_le_mul_left (3^t) hqu
    rw [←hy] at hh
    have ht' : 0<(3:Nat)^t := by positivity
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast (show 3^t<2^c*p^d by omega))
  apply (lt_div_iff₀ hpl).mpr
  rw [mul_assoc,he,←mul_assoc]
  refine (noPlan80 H hw he hlo hl hf).trans ?_
  rw [←log_pow,←log_pow,←log_mul (by positivity) (by positivity)]
  exact log_lt_log (by positivity) (by linarith)

/-- In this orientation q is small enough to bound the ternary parameter
    by the original exponent t. -/
private theorem dirBig89 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hbd : b < d) (hac : a ≤ c) (hw : 6250 ≤ w) (he : w*log p=(t:ℝ)*log 3) :
    w^3 < (t:ℝ) := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := id H
  obtain ⟨hr1,_,_,_,_,_,_,_,hdiv,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  rw [min_eq_left hac] at hdiv
  have hpow : 2^(a-2)≤t-u := Nat.le_of_dvd (by omega) hdiv
  have hbin : 2^a ≤ 4*(t-u) := by
    rw [show 2^a=4*2^(a-2) by
      rw [show 4=(2:ℕ)^2 by decide, ←pow_add,Nat.add_sub_cancel' (by omega)]]
    omega
  have htwo : 2^a < 3^t := by
    have hg (l : ℕ) (hl : 2 ≤ l) : 4*l < 3^l := by
      induction l,hl using Nat.le_induction with
      | base => decide
      | succ l hl ih => rw [pow_succ]; omega
    exact hbin.trans_lt ((Nat.mul_le_mul_left 4 (Nat.sub_le t u)).trans_lt (hg t (by omega)))
  obtain ⟨_,_,_,_,_,_,_,_,hpq,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  obtain ⟨hw0,_,_,_,hw2,hy'⟩ := norm_log850 h5 h11 (by omega) hu hpq hy hhalf
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hpl := log_pos hp1
  have h3p : (0:ℝ)<log 3 := by positivity
  have hw' : 0<w := by linarith only [hw]
  have hwdef : (t:ℝ)*log 3/log p = w := by rw [←he,mul_div_cancel_right₀ _ hpl.ne']
  rw [hwdef] at hy'
  rw [min_eq_left hbd.le,hwdef] at hw2
  have hqle : q < 3^t*p^b := by
    rw [hr1,pow_one] at hx
    exact lt_of_le_of_lt (by omega : q ≤ 2^a*p^b) (Nat.mul_lt_mul_of_pos_right htwo (pow_pos hp.pos _))
  have hz : log q/log p < 2*w := by
    have hq0 : 0<(q:ℝ) := by exact_mod_cast hq.pos
    have hh := log_lt_log hq0 (by exact_mod_cast hqle : (q:ℝ) < 3^t*p^b)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hh
    apply (div_lt_iff₀ hpl).mpr
    linarith only [hh,he,mul_lt_mul_of_pos_right hw2 hpl,mul_pos hw' hpl]
  have h14 : 1.4*log 3 ≤ log p := by
    have h' : (3:ℝ)^7 ≤ (p:ℝ)^5 := (show (3:ℝ)^7 ≤ 5^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h5) _)
    have h'' := log_le_log (by norm_num : (0:ℝ) < 3^7) h'
    rw [Real.log_pow,Real.log_pow] at h''
    push_cast at h''
    linarith only [h'']
  have htw : 1.4*w≤t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left h14 hw'.le]
  have hcub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6250) hw 3
  have hbig := dirHeight89 H hw' he (by linarith only [hcub] : (1:ℝ)≤32*w^3) (reuse85 hw htw)
  rw [hy'] at hbig
  have ht' : 2*(u:ℝ)+1 ≤ t := by exact_mod_cast (show 2*u+1≤t by omega)
  apply lt_of_mul_lt_mul_right _ hw'.le
  linarith only [hbig,mul_le_mul_of_nonneg_left hz.le (Nat.cast_nonneg u : (0:ℝ)≤u),
    mul_le_mul_of_nonneg_right ht' hw'.le, show 0 < w^3*w by positivity]

/-- A short way to recover the strip for the increasing branch.
    It bypasses the older finite sieve. -/
theorem dirStrip89 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hbd : b < d) (hac : a ≤ c) : 40000 ≤ p ∧ t < 2*p := by
  obtain ⟨hp,_,h5,_,_,_,_,_,_,_,hu,_,ht,_⟩ := id H
  let w := (t:ℝ)*log 3/log p
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hP := log_pos hp1
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hP.ne'
  rcases lt_or_ge w 6250 with h|h
  · have h40 := floor87 H h he
    refine ⟨h40,large_p_limit h40 (fun _ => ?_)⟩
    have hh : log ((3:ℝ)^t) < log ((p:ℝ)^6250) := by
      rw [log_pow,log_pow]
      push_cast
      linarith only [he,mul_lt_mul_of_pos_right h hP]
    exact_mod_cast ((log_lt_log_iff (by positivity) (by positivity)).mp hh).le
  have ht' := dirBig89 H hbd hac h he
  have h0 : 0<w := by linarith only [h]
  have ht0 : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have htw : (t:ℝ) ≤ w*log p := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left Dir23.logThree.1 ht0.le,ht0]
  have hP' : w^2 < log p := by
    apply lt_of_mul_lt_mul_left _ h0.le
    linarith only [ht',htw]
  have hL : 24 < log p := by nlinarith only [h,hP']
  have h4 := pow_div_factorial_le_exp (log p) hP.le 4
  rw [exp_log (by linarith only [hp1] : (0:ℝ)<p)] at h4
  norm_num [Nat.factorial] at h4
  have hp40 : (40000:ℝ) ≤ p := by
    have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤40) (by nlinarith only [h,hP'] : 40 ≤ log p) 4
    linarith only [h4,hm]
  have htp : (t:ℝ) < 2*p := by
    have hm : w < log p := by nlinarith only [h,hP']
    have hv := mul_lt_mul_of_pos_right hm hP
    have hs : (12:ℝ) ≤ (log p)^2 := by nlinarith only [hL]
    linarith only [htw,hv,h4,mul_le_mul_of_nonneg_right hs (sq_nonneg (log p))]
  exact ⟨by exact_mod_cast hp40,by exact_mod_cast htp⟩

end Stage89
#print axioms Stage89.dirStrip89
