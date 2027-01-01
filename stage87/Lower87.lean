import Direct86
import Plan87

namespace Stage87
open Real Cubic850 Stage80 Stage84 Stage85
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6500

/-- Prime cutoff from the direct branch in stage 86. -/
theorem floor87 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) {w : ℝ} (hw : w < 6250)
    (he : w*log p=(t:ℝ)*log 3) : 40000 ≤ p := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := H
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hdiv,hndiv⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have hnd : ¬ p∣t-u := by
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

/-- Half-exponent bound when d is the smaller exponent. -/
theorem half87 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hdb : d≤b) :
    2*(d:ℝ)*log p ≤ (t:ℝ)*log 3 := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := H
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  rw [min_eq_right hdb] at hhalf
  have h3 : p^(2*d) ≤ 3^t := by
    rw [Nat.mul_comm 2 d,pow_mul]
    exact (Nat.pow_le_pow_left hhalf.le 2).trans (by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hL := log_le_log (by positivity : 0<(p:ℝ)^(2*d))
    (show (p:ℝ)^(2*d)≤(3:ℝ)^t by exact_mod_cast h3)
  rw [Real.log_pow,Real.log_pow] at hL
  push_cast at hL
  exact hL

/-- The ternary estimate forces the dyadic precision and the
smallness of the remaining factor needed for cubic interpolation. -/
theorem lower87 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hdb : d≤b)
    (hw : 266 * Real.log p ≤ (t:ℝ)*Real.log 3) :
    1400000 ≤ c ∧ (p^d)^50 ≤ 2^c := by
  have hL := half87 H hdb
  have H' := H
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := H'
  let w := (t:ℝ)*log 3/log p
  have h14 : 1.4*log 3 ≤ log p := by
    have h' : (3:ℝ)^7 ≤ (p:ℝ)^5 := (show (3:ℝ)^7 ≤ 5^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h5) _)
    have h'' := log_le_log (by norm_num : (0:ℝ) < 3^7) h'
    rw [Real.log_pow,Real.log_pow] at h''
    push_cast at h''
    linarith only [h'']
  have hP : 1 ≤ log p := by linarith only [h14,Cubic850.Dir23.logThree.1]
  have pp := hp.pos
  have hp0 : 0<(p:ℝ) := by positivity
  have hpl : 0 < log p := by linarith only [hP]
  have h3p : 0 < log 3 := by positivity
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hw' : 266 ≤ w := (le_div_iff₀ hpl).mpr hw
  have hw0 : 0<w := by linarith only [hw']
  have htw : 1.4*w≤t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left h14 hw0.le]
  have hYlow : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p := by
    have hqu : 3≤q^u := (show 3≤q by omega).trans
      (by simpa using Nat.pow_le_pow_right hq.pos (by omega : 1≤u))
    have hh := Nat.mul_le_mul_left (3^t) hqu
    rw [←hy] at hh
    have ht' : 0<(3:Nat)^t := by positivity
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast (show 3^t<2^c*p^d by omega))
  have hpos : 0<(t:ℝ)*log 3 := by rw [←he]; positivity

  have hbound : 2394 ≤ (t:ℝ) ∧
      420*((t:ℝ)*log 3) < (c:ℝ)*log 2+(d:ℝ)*log p := by
    rcases lt_or_ge w 6250 with hup|hl
    · have h40 := floor87 H hup he
      have h9 := log_le_log (by norm_num : (0:ℝ)<3^9)
        (by exact_mod_cast ((by decide : (3:ℕ)^9 ≤ 40000).trans h40) : (3:ℝ)^9 ≤ p)
      rw [Real.log_pow] at h9
      push_cast at h9
      have h9t : 9*w ≤ t := by
        apply le_of_mul_le_mul_right _ h3p
        linarith only [he,mul_le_mul_of_nonneg_left h9 hw0.le]
      have hbig := noPlan80 H hw0 he hYlow (by norm_num : (1:ℝ)≤420)
        (plan87 t w hw' hup.le h9t)
      rw [mul_assoc] at hbig
      exact ⟨by linarith only [hw',h9t],hbig⟩
    · have hcub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6250) hl 3
      have hbig := noPlan80 H hw0 he hYlow (by linarith only [hcub] : (1:ℝ)≤32*w^3)
        (reuse85 hl htw)
      rw [mul_assoc] at hbig
      exact ⟨by linarith only [htw,hl],
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hcub]) hpos.le) hbig⟩
  obtain ⟨hmin,hbig⟩ := hbound
  constructor
  · have h2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg c)
    have h3 := mul_le_mul_of_nonneg_left Cubic850.Dir23.logThree.1 (Nat.cast_nonneg t)
    exact_mod_cast (show (1400000:ℝ) ≤ c by linarith only [hmin,h2,h3,hbig,hL])
  · have hg : ((p:ℝ)^d)^50 ≤ 2^c := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow,Real.log_pow]
      push_cast
      linarith only [hL,hbig,hpos]
    exact_mod_cast hg

end Stage87
#print axioms Stage87.floor87
#print axioms Stage87.half87
#print axioms Stage87.lower87
