import SmallGrowth85
import SmallVar85
import SmallPlan85
import Close84

namespace Stage85
open Real Cubic850 Stage80 Stage84
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6500

private theorem floor85 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850) {w : ℝ} (hw : w < 6250)
    (he : w*log p=(t:ℝ)*log 3) : 40000 ≤ p := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := H
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hdiv,hndiv⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have hnd : ¬ p∣t-3 := by
    intro hh
    have hl := (hdiv hh).2.2.2
    have hlt : p^6250 < 3^t := hl.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have hlog := log_lt_log (by positivity : 0<(p:ℝ)^6250)
      (by exact_mod_cast hlt : (p:ℝ)^6250<3^t)
    rw [Real.log_pow,Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog,he,mul_lt_mul_of_pos_right hw hpl]
  letI : Fact p.Prime := ⟨hp⟩
  by_contra! hsmall
  have hp6 := Nat.le_of_dvd hb h6
  have hg := Nat.one_lt_pow (by omega : p-1 ≠ 0) (by decide : 1 < 3)
  have hval := (hndiv hnd).1
  exact base_cube_test h5 hsmall (hp.odd_of_ne_two (by omega))
    ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))

/-- The cubic inverse orientation has no prime below or at the earlier
    analytic threshold. There is no lower bound on p beyond Family850. -/
theorem small85 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850) (hca : c<a) :
    970000000000000 < p := by
  by_contra! hmax
  have hb630 := family84 H
  have H' := H
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := H'
  obtain ⟨hbin,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [min_eq_left (show b≤d by omega),Nat.sub_eq_zero_of_le (by omega : 3≤t),Nat.add_zero] at hhalf
  have h3 : p^(2*b) ≤ 3^t := by
    rw [Nat.mul_comm 2 b,pow_mul]
    exact (Nat.pow_le_pow_left hhalf.le 2).trans (by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  let w := (t:ℝ)*log 3/log p
  have h14 : 1.4*log 3 ≤ log p := by
    have h' : (3:ℝ)^7 ≤ (p:ℝ)^5 := (show (3:ℝ)^7 ≤ 5^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h5) _)
    have h'' := log_le_log (by norm_num : (0:ℝ) < 3^7) h'
    rw [Real.log_pow,Real.log_pow] at h''
    push_cast at h''
    linarith only [h'']
  have hP : 1 ≤ log p := by linarith only [h14,Cubic850.Dir23.logThree.1]
  have h35 : log p ≤ 35*log 3 := by
    have hhi := log_le_log (show (0:ℝ)<p by exact_mod_cast hp.pos)
      (by exact_mod_cast hmax.trans (by decide : 970000000000000 ≤ (3:ℕ)^35) : (p:ℝ) ≤ 3^35)
    rw [Real.log_pow] at hhi
    simpa using hhi
  have pp := hp.pos
  have hp0 : 0<(p:ℝ) := by positivity
  have hpl : 0 < log p := by linarith only [hP]
  have h3p : 0 < log 3 := by positivity
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hw : 1260 ≤ w := by
    have hL := log_le_log (by positivity : 0<(p:ℝ)^(2*b))
      (show (p:ℝ)^(2*b)≤(3:ℝ)^t by exact_mod_cast h3)
    rw [Real.log_pow,Real.log_pow] at hL
    push_cast at hL
    have hb' : (630:ℝ)≤b := by exact_mod_cast hb630
    exact (le_div_iff₀ hpl).mpr (by linarith only [hL,mul_le_mul_of_nonneg_right hb' hpl.le])
  have hw0 : 0<w := by linarith only [hw]
  have htw : 1.4*w≤t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left h14 hw0.le]
  have hwt : (t:ℝ)≤35*w := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left h35 hw0.le]
  have ht300 : 300≤t := by
    exact_mod_cast (show (300:ℝ)≤t by linarith only [htw,hw])
  have hd' := variableRaw85 H hca ht300 hP
  push_cast at hd'
  have hdegree := smallQuadratic85 hP (by linarith only [h35,Cubic850.Dir23.logThree.2])
    hw hwt (by exact_mod_cast (show 0<d by omega) : (0:ℝ)<d) (by linarith only [hd'])
  have htwo : 2^c < 3^t := by
    have hg (l : ℕ) (hl : 2 ≤ l) : 4*l < 3^l := by
      induction l,hl using Nat.le_induction with
      | base => decide
      | succ l hl ih => rw [pow_succ]; omega
    exact hbin.trans_lt ((Nat.mul_le_mul_left 4 (Nat.sub_le t 3)).trans_lt (hg t (by omega)))
  have htwo' := log_lt_log (by positivity : 0<(2:ℝ)^c)
    (by exact_mod_cast htwo : (2:ℝ)^c<3^t)
  rw [Real.log_pow,Real.log_pow] at htwo'
  have hYlow : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p := by
    have hqu : 3≤q^3 := (show 3≤q by omega).trans
      (by simpa using Nat.pow_le_pow_right hq.pos (by decide : 1≤3))
    have hh := Nat.mul_le_mul_left (3^t) hqu
    rw [←hy] at hh
    have ht' : 0<(3:Nat)^t := by positivity
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast (show 3^t<2^c*p^d by omega))
  have hup : w < 6250 := by
    by_contra! hl
    have hcub := one_le_pow₀ (show 1 ≤ w by linarith only [hw]) (n:=3)
    have hbig := noPlan80 H hw0 he hYlow (by linarith only [hcub] : (1:ℝ)≤32*w^3)
      (reuse85 hl htw)
    rw [mul_assoc,←he] at hbig
    have hlow : 32*w^3*w < w+d := by
      apply lt_of_mul_lt_mul_right _ hpl.le
      linarith only [hbig,he,htwo']
    have hw2 := mul_le_mul_of_nonneg_right hw hw0.le
    have hw4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1260) hw 2
    linarith only [hlow,hdegree,hw2,mul_le_mul_of_nonneg_right hw4 (sq_nonneg w),hw0]
  have h40 := floor85 H hup he
  have h9 := log_le_log (by norm_num : (0:ℝ)<3^9)
    (by exact_mod_cast ((by decide : (3:ℕ)^9 ≤ 40000).trans h40) : (3:ℝ)^9 ≤ p)
  rw [Real.log_pow] at h9
  push_cast at h9
  have h9t : 9*w ≤ t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left h9 hw0.le]
  have hbig := noPlan80 H hw0 he hYlow (by norm_num : (1:ℝ)≤40000001)
    (smallPlan85 t w hw (by linarith only [hup]) h9t)
  have hdegree' : (d:ℝ)<40000000*w := by
    linarith only [hdegree,mul_le_mul_of_nonneg_right hup.le hw0.le,hw0]
  linarith only [he,hbig,htwo',mul_lt_mul_of_pos_right hdegree' hpl]

end Stage85
#print axioms Stage85.small85

