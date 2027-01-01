import Close76
import TernaryLow67
import Extremos21

namespace Stage77
open Real Cubic850
set_option maxHeartbeats 1500000

/-- A logarithmic window with the actual binary and ternary heights.
    The estimate is independent of an upper bound on the binary height or on u. -/
theorem window77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    ∃ w : ℝ, 2*(b:ℝ) ≤ w ∧ 31*w≤t ∧ w*log p=(t:ℝ)*log 3 ∧
      (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p ∧
      (c:ℝ)*log 2+(d:ℝ)*log p < w*log p+(u:ℝ)*log q ∧
      (u:ℝ)*log q < ((a:ℝ)*u)*log 2+((b:ℝ)*u)*log p := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  obtain ⟨hr1,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  have hbd' : b ≤ d := by rw [add_mul] at hbd; omega
  rw [min_eq_left hbd',Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  have h3 : p^(2*b) ≤ 3^t := by
    rw [Nat.mul_comm 2 b,pow_mul]
    exact (Nat.pow_le_pow_left hhalf.le 2).trans (by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  let w := (t:ℝ)*log 3/log p
  have hpR : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : 0<(p:ℝ) := by positivity
  have hpl := log_pos hpR
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq.pos
  have h3p := log_pos (show (1:ℝ)<3 by norm_num)
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hw : 2*(b:ℝ) ≤ w := by
    have H := log_le_log (by positivity : 0<(p:ℝ)^(2*b))
      (show (p:ℝ)^(2*b)≤(3:ℝ)^t by exact_mod_cast h3)
    rw [Real.log_pow,Real.log_pow] at H
    push_cast at H
    exact (le_div_iff₀ hpl).mpr H
  have hpow : (3:ℝ)^31≤p := by
    exact_mod_cast (show (3:Nat)^31≤p by
      exact (by decide : (3:Nat)^31≤970000000000000).trans hpmin.le)
  have hlog31 := log_le_log (by positivity : 0<(3:ℝ)^31) hpow
  rw [Real.log_pow] at hlog31
  push_cast at hlog31
  have htw : 31*w≤t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left hlog31 (show 0≤w by unfold w; positivity)]
  have hYlow : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p := by
    have hqu : 3≤q^u := (show 3≤q by omega).trans
      (by simpa using Nat.pow_le_pow_right hq.pos (by omega : 1≤u))
    have H : 3^t<2^c*p^d := by
      have hh := Nat.mul_le_mul_left (3^t) hqu
      rw [←hy] at hh
      have H : 0<(3:Nat)^t := by positivity
      omega
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast H)
  have hYup : (c:ℝ)*log 2+(d:ℝ)*log p<w*log p+(u:ℝ)*log q := by
    have H : 2^c*p^d<3^t*q^u := by omega
    rw [he,←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_pow,
      ←Real.log_mul (by positivity) (by positivity),←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast H)
  rw [hr1,pow_one] at hx
  have hqX : q < 2^a*p^b := by omega
  have hqlog := log_lt_log hq0 (show (q:ℝ)<2^a*(p:ℝ)^b by exact_mod_cast hqX)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hqlog
  refine ⟨w,hw,htw,he,hYlow,hYup,?_⟩
  have hu0 : 0<(u:ℝ) := by exact_mod_cast (show 0<u by omega)
  linarith only [mul_lt_mul_of_pos_left hqlog hu0]

/-- At every feasible determinant plan, the right-hand logarithmic
    height must strictly exceed its proposed upper bound. -/
theorem noPlan77 {p q a b c d t u r : ℕ} {w L : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hw : 0<w)
    (he : w*log p=(t:ℝ)*log 3)
    (hl : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p) (hL : 1≤L)
    (hP : Stage76.feasible76 t w L ∨ Cubic850.feasible21 t w L) :
    L*(t:ℝ)*log 3 < (c:ℝ)*log 2+(d:ℝ)*log p := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,_,hcd,_,hd6,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  have hod : Odd d := Nat.odd_iff.mpr (by omega)
  have h3d : ¬3∣d := by omega
  obtain ⟨B,hB,hodd,hCong⟩ := signedLow67 hy hod hp h5
  by_contra! hupper
  rcases hP with P|P
  · exact Stage76.close76 hB hodd h3d hod hcd hCong hw h5 (by omega) hL he hl hupper P
  · exact closeLow67 hB hodd h3d hod hcd hCong hw h5 (by omega) hL he hl hupper P

end Stage77
#print axioms Stage77.window77
#print axioms Stage77.noPlan77
