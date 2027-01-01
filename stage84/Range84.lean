import Close84
import Cubic81

namespace Stage84
open Real Cubic850 Stage77 Stage78 Stage79 Stage80 Stage81
set_option maxHeartbeats 2400000

private theorem fixedExp84 : (11300000000000000:ℝ) < exp 36.97 := by
  have he : (2.71828:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have hf : (2.63:ℝ) ≤ exp 0.97 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.97) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have H := mul_le_mul (pow_le_pow_left₀ (by norm_num) he 36) hf (by norm_num) (by positivity)
  rw [←Real.exp_nat_mul,←Real.exp_add] at H
  exact lt_of_lt_of_le (by norm_num : (11300000000000000:ℝ) < 2.71828^36*2.63) (by convert H using 1; norm_num)

/-- A polynomial upper bound in log d is incompatible with d ≥ exp(36.97).
    Each of the four factors grows more slowly than exp((L-36.97)/4). -/
private theorem escapeBound84 {L : ℝ} (h : 36.97 ≤ L) :
    2250000000*(L+17.4)^2*(L+4)^2 < exp L := by
  let v := (L-36.97)/4
  have hl := Real.add_one_le_exp v
  have h1 : L+17.4 ≤ 54.37*exp v := by unfold v at *; linarith only [h,hl]
  have h2 : L+4 ≤ 40.97*exp v := by unfold v at *; linarith only [h,hl]
  have hpos : 0 < L := by linarith
  calc
    _ ≤ 2250000000*(54.37*exp v)^2*(40.97*exp v)^2 := by gcongr
    _ = (2250000000*54.37^2*40.97^2)*(exp v)^4 := by ring
    _ < exp 36.97*(exp v)^4 := mul_lt_mul_of_pos_right
      (lt_trans (by norm_num) fixedExp84) (by positivity)
    _ = exp L := by
      rw [←Real.exp_nat_mul, ←Real.exp_add]
      unfold v
      congr 1
      push_cast
      ring

private theorem logLog84 {P : ℝ} (hp : 0<P) (hp' : P≤33000000) :
    log P ≤ 17.4 := by
  apply (Real.log_le_iff_le_exp hp).mpr
  have he : (2.71828:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have hf : (1.4:ℝ) ≤ exp 0.4 := by linarith only [Real.add_one_le_exp 0.4]
  have H := mul_le_mul (pow_le_pow_left₀ (by norm_num) he 17) hf (by norm_num) (by positivity)
  rw [←Real.exp_nat_mul,←Real.exp_add] at H
  refine hp'.trans ((le_trans (by norm_num : (33000000:ℝ)≤2.71828^17*1.4) H).trans ?_)
  rw [exp_le_exp]
  norm_num

/-- The projective lower bound b ≥ 630 forces a large cubic shift even
    when the quotient k is one. No logarithmic forms estimate is used. -/
theorem inverseShift84 {p q a b c d t r : ℕ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    ∃ w : ℝ, w*log p=(t:ℝ)*log 3 ∧ 1678.6 < w ∧
      exp (√w-4) + 0.98*w < d ∧ 36.97 < log d ∧ w < (log d+4)^2 := by
  obtain ⟨w,hw,_,he,_⟩ := window77 h hpmin hca
  have hb : (630:ℝ) ≤ b := by exact_mod_cast family84 h
  obtain ⟨k,hk,hg,hc,_⟩ := quotient79 h hpmin hca
  have H := (slope81 h hpmin hca he (by linarith only [hw,hb]) hk hg hc).1
  have hp := primeLog79 hpmin
  have hp0 : 0 < log p := by linarith only [hp]
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  have hw' : 1678.6 < w := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [H,hp,mul_le_mul_of_nonneg_right hb
      (show 0≤(k:ℝ)*log p by positivity),mul_le_mul_of_nonneg_left hp
      (sub_nonneg.mpr hk1),hk1]
  have hg' := (growth80 h hpmin hca he (by linarith only [hw'])).2
  unfold target80 at hg'
  have hex : exp (√w-4)<d := by linarith only [hg',hw']
  have hl := log_lt_log (exp_pos _) hex
  rw [log_exp] at hl
  have hs : 40.97 ≤ √w :=
    (le_sqrt (by norm_num) (by linarith only [hw'])).mpr (by linarith only [hw'])
  refine ⟨w,he,hw',hg',by linarith only [hs,hl],?_⟩
  have hh := pow_lt_pow_left₀ (show √w < log d + 4 by linarith only [hl])
    (sqrt_nonneg w) (by decide : (2:ℕ)≠0)
  rwa [sq_sqrt (by linarith only [hw'])] at hh

/-- The remaining inverse range for the cubic system. The determinant
    with degree depending on log(d log p) gives the bound on p directly.
    In particular there is no Matveev hypothesis here. -/
theorem inverse84 {p q a b c d t r : ℕ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    3^30000000 < p ∧ 11300000000000000 < d ∧
      630 ≤ padicValNat p (3^(p-1)-1) := by
  obtain ⟨w,he,hw,_,hl,hW⟩ := inverseShift84 h hpmin hca
  have hd0 : 0 < (d:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,hd,_⟩ := h
    exact_mod_cast (show 0<d by omega)
  have hexd := exp_lt_exp.mpr hl
  rw [exp_log hd0] at hexd
  refine ⟨?_,by exact_mod_cast fixedExp84.trans hexd,?_⟩
  · by_contra! hsmall
    generalize hn : 30000000 = n at hsmall
    have hpL := primeLog79 hpmin
    have hp0 : 0 < log p := by linarith only [hpL]
    have hP := log_le_log (show (0:ℝ)<p by exact_mod_cast (show 0<p by omega))
      (show (p:ℝ) ≤ 3^n by exact_mod_cast hsmall)
    rw [Real.log_pow,← hn] at hP
    push_cast at hP
    have hll := logLog84 hp0 (by linarith only [hP,logThreeUpper78])
    have hmax : max 29 (log ((d:ℝ)*log p)) ≤ log d + 17.4 := by
      rw [Real.log_mul hd0.ne' hp0.ne']
      exact max_le (by linarith only [hl]) (by linarith only [hll])
    have ht : (t:ℝ) ≤ (log d+4)^2 * 30000000 := by
      have hw0 : 0<w := by linarith only [hw]
      have ht' : (t:ℝ) ≤ w * 30000000 := by
        apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<3))
        linarith only [he, mul_le_mul_of_nonneg_left hP hw0.le]
      exact ht'.trans (mul_le_mul_of_nonneg_right hW.le (by norm_num))
    have hb := escapeBound84 hl.le
    rw [exp_log hd0] at hb
    apply (lt_irrefl (d:ℝ))
    have hmax0 := (le_max_left (29:ℝ) (log ((d:ℝ)*log p)))
    have hnonneg : 0 ≤ max 29 (log ((d:ℝ)*log p)) := by linarith only [hmax0]
    calc
      _ < 25*(max 29 (log ((d:ℝ)*log p)))^2 * (3:ℕ)*t := variableAll79 h hca hpL
      _ ≤ 25*(log d + 17.4)^2 * (3:ℕ)*((log d+4)^2*30000000) := by gcongr
      _ = 2250000000*(log d + 17.4)^2*(log d+4)^2 := by push_cast; ring
      _ < _ := hb
  · rw [(valuations79 h hpmin hca).1]
    exact family84 h

/-- The alternative from the previous multiplier estimates. -/
theorem noScoped84 {p q a b c d t r : ℕ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p) : False := by
  obtain ⟨k,hk,_,_,hbk,_⟩ := sharp81 h hpmin hca hm
  have := (Nat.le_mul_of_pos_right b hk).trans hbk
  have := family84 h
  omega

/-- Both upper branches are impossible under the archived height inputs
    at large p. When a ≤ c the lower bound on p is unnecessary. -/
theorem heights84 {p q a b c d t r : ℕ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (inp : HeightsInputs850) (hs : a≤c ∨ 970000000000000<p) : d < b ∧ a≤c := by
  have hcopy := h
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := hcopy
  obtain ⟨_,cert⟩ := absolute850 inp hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy
  have hac : a≤c := by
    by_contra! hca
    have hd' := (inverse84 h (hs.resolve_left (by omega)) hca).2.1
    have := cert.d_limit
    omega
  have hne : d≠b := by
    obtain ⟨_,hod,_⟩ :=
      algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
    have := Nat.odd_iff.mp hod
    omega
  refine ⟨?_,hac⟩
  by_contra! hbd
  have := (cert.high (by omega) hac).1
  have := family84 h
  omega

end Stage84
#print axioms Stage84.inverseShift84
#print axioms Stage84.inverse84
#print axioms Stage84.noScoped84
#print axioms Stage84.heights84
