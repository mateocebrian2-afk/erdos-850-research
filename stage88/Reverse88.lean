import Lower87
import Cubic87
import SmallPlan85

namespace Stage88
open Real Cubic850 Stage80 Stage85 Stage87
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6500

/- The shift estimates are adapted from Lower87. Here the smaller
   exponent is b. The final comparison uses the factor 22 in cubic87. -/
private theorem reverseHalf88 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b≤d) :
    2*(b:ℝ)*log p ≤ (t:ℝ)*log 3 := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := H
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  rw [min_eq_left hbd] at hhalf
  have h3 : p^(2*b) ≤ 3^t := by
    rw [Nat.mul_comm 2 b,pow_mul]
    exact (Nat.pow_le_pow_left hhalf.le 2).trans (by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hL := log_le_log (by positivity : 0<(p:ℝ)^(2*b))
    (show (p:ℝ)^(2*b)≤(3:ℝ)^t by exact_mod_cast h3)
  rw [Real.log_pow,Real.log_pow] at hL
  push_cast at hL
  exact hL

private theorem reverseCore88 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b ≤ d) (hu3 : 3 ∣ u)
    (N L : ℝ) (hn : 266 ≤ N) (hn' : N ≤ 2*(b:ℝ))
    (hlow : 420 ≤ L) (hhigh : L ≤ 32*N^3)
    (hplan : ∀ w : ℝ, N ≤ w → w < 6250 → 9*w ≤ t → feasible80 t w L) :
    2*L*(b:ℝ) < 23*(d:ℝ) := by
  have hL := reverseHalf88 H hbd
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
  have hw : N ≤ w := (le_div_iff₀ hpl).mpr
    ((mul_le_mul_of_nonneg_right hn' hpl.le).trans hL)
  have hw' := hn.trans hw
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
      L*((t:ℝ)*log 3) < (c:ℝ)*log 2+(d:ℝ)*log p := by
    rcases lt_or_ge w 6250 with hup|hl
    · have h40 := floor87 H hup he
      have h9 := log_le_log (by norm_num : (0:ℝ)<3^9)
        (by exact_mod_cast ((by decide : (3:ℕ)^9 ≤ 40000).trans h40) : (3:ℝ)^9 ≤ p)
      rw [Real.log_pow] at h9
      push_cast at h9
      have h9t : 9*w ≤ t := by
        apply le_of_mul_le_mul_right _ h3p
        linarith only [he,mul_le_mul_of_nonneg_left h9 hw0.le]
      have hbig := noPlan80 H hw0 he hYlow (by linarith only [hlow] : (1:ℝ)≤L)
        (hplan w hw hup h9t)
      rw [mul_assoc] at hbig
      exact ⟨by linarith only [hw',h9t],hbig⟩
    · have hcub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6250) hl 3
      have hbig := noPlan80 H hw0 he hYlow (by linarith only [hcub] : (1:ℝ)≤32*w^3)
        (reuse85 hl htw)
      rw [mul_assoc] at hbig
      have hN := pow_le_pow_left₀ (by linarith only [hn] : (0:ℝ)≤N) hw 3
      exact ⟨by linarith only [htw,hl],
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hN,hhigh]) hpos.le) hbig⟩
  obtain ⟨hmin,hbig⟩ := hbound
  by_contra! hsmall
  have h23 : 23*((d:ℝ)*log p) ≤ L*((t:ℝ)*log 3) := by
    linarith only [mul_le_mul_of_nonneg_right hsmall hpl.le,
      mul_le_mul_of_nonneg_left hL (by linarith only [hlow] : 0 ≤ L)]
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg c)
  have h3 := mul_le_mul_of_nonneg_left Cubic850.Dir23.logThree.1 (Nat.cast_nonneg t)
  have hc' : 21000 ≤ c := by
    exact_mod_cast (show (21000:ℝ) ≤ c by
      linarith only [hmin,h2,h3,hbig,h23,mul_le_mul_of_nonneg_right hlow hpos.le])
  have hm : (p^d)^22 ≤ 2^c := by
    have hg : ((p:ℝ)^d)^22 ≤ 2^c := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow,Real.log_pow]
      push_cast
      linarith only [h23,hbig]
    exact_mod_cast hg
  obtain ⟨_,_,_,hcop,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  have htc := hcop.coprime_dvd_right hu3
  obtain ⟨m,heq⟩ := hu3
  have he' : 2^c*p^d+1=3^t*(q^m)^3 := by
    rw [hy,←pow_mul,heq,mul_comm m 3]
  exact cubic87 (by omega) (Or.inr ⟨hc',hm⟩) htc (pow_pos hq.pos _) he'

/-- The factor 420 forces d above 840 b / 23 once b ≥ 133. -/
theorem reverse88 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b ≤ d)
    (hu3 : 3 ∣ u) (hb : 133 ≤ b) : 840*b < 23*d := by
  have hh := reverseCore88 H hbd hu3 266 420 (by norm_num)
    (by exact_mod_cast (show 266 ≤ 2*b by omega)) (by norm_num) (by norm_num)
    (fun w hw hhi => plan87 t w hw hhi.le)
  norm_num at hh
  exact_mod_cast hh

/-- The factor 40000001 gives the stronger bound from b ≥ 630. -/
theorem reverseStrong88 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b ≤ d)
    (hu3 : 3 ∣ u) (hb : 630 ≤ b) : 80000002*b < 23*d := by
  have hh := reverseCore88 H hbd hu3 1260 40000001 (by norm_num)
    (by exact_mod_cast (show 1260 ≤ 2*b by omega)) (by norm_num) (by norm_num)
    (fun w hw hhi => smallPlan85 t w hw (by linarith only [hhi]))
  norm_num at hh
  exact_mod_cast hh

/-- Above the last cutoff, L = 32 (2 b)^3 is available directly,
    since w ≥ 2 b ≥ 6250 throughout this branch. -/
theorem reverseQuartic88 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hbd : b ≤ d)
    (hu3 : 3 ∣ u) (hb : 3125 ≤ b) : 512*b^4 < 23*d := by
  have hn : 6250 ≤ 2*(b:ℝ) := by exact_mod_cast (show 6250 ≤ 2*b by omega)
  have hcub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6250) hn 3
  have hh := reverseCore88 H hbd hu3 (2*b) (32*(2*(b:ℝ))^3)
    (by linarith only [hn]) le_rfl (by linarith only [hcub]) le_rfl
    (fun w hw hhi => (hhi.not_ge (hn.trans hw)).elim)
  have h : 512*(b:ℝ)^4 < 23*d := by linarith only [hh]
  exact_mod_cast h

end Stage88
#print axioms Stage88.reverse88
#print axioms Stage88.reverseStrong88
#print axioms Stage88.reverseQuartic88
