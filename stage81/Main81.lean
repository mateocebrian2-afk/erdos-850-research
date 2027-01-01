import Caps81
import Slope81

namespace Stage81
open Cubic850 Stage77 Stage78 Stage79 Stage80 Real
set_option maxHeartbeats 2400000

/-- The multiplier bound on the cubic branch. All three comparisons
    are independent of any triangular interpolation or list filter. -/
theorem cubic81 {p q a b c d t r : ℕ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p) :
    ∃ k : ℕ, 0<k ∧ t-3=Nat.gcd (t-3) (p-1)*k ∧ Nat.Coprime k 3 ∧
      b*k≤318 ∧ ((p:ℝ)<3^1000 → b*k≤300) ∧ ((p:ℝ)<3^100 → b*k≤270) := by
  obtain ⟨k,hk,hg,hc,hl⟩ := quotient79 h hpmin hca
  obtain ⟨w,hb,_,he,_⟩ := window77 h hpmin hca
  obtain ⟨ha,h1000,h100⟩ := caps81 h hpmin hca he hm
  have hcopy := h
  obtain ⟨_,_,_,_,_,_,h6,hpos,_⟩ := hcopy
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  have hw : 0<w := by
    have H : 0<(b:ℝ) := by exact_mod_cast hpos
    linarith only [hb,H]
  have hdiv : 6 ∣ b*k := dvd_mul_of_dvd_left h6 _
  have small (v : ℕ) (hv : (p:ℝ)<3^v) : (t:ℝ)<v*w := by
    have H := Real.log_lt_log (show (0:ℝ)<p by positivity) hv
    rw [Real.log_pow] at H
    apply lt_of_mul_lt_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<3)).le
    linarith only [he,mul_lt_mul_of_pos_left H hw]
  have natbound (n : ℕ) (h' : (b:ℝ)*k<n) : b*k<n := by exact_mod_cast h'
  refine ⟨k,hk,hg,hc,?_⟩
  rcases lt_or_ge w 450 with hw'|hw'
  · have H : 2*(b:ℝ)*k<w := by
      apply lt_of_mul_lt_mul_right _ hp0.le
      linarith only [hl,he]
    have hn := natbound 225 (by push_cast; linarith only [H,hw'])
    exact ⟨by omega,fun _ => by omega,fun _ => by omega⟩
  obtain ⟨_,hs,hs'⟩ := slope81 h hpmin hca he hw' hk hg hc
  have hh (hh' : (t:ℝ)<1000*w) : b*k≤300 := by
    have H := natbound 306 (by push_cast; linarith only [hs,h1000 hh'])
    omega
  refine ⟨?_,fun hp => hh (by simpa using small 1000 hp),?_⟩
  · rcases lt_or_ge (t:ℝ) (1000*w) with hl'|hl'
    · exact (hh hl').trans (by decide)
    have H := natbound 324 (by push_cast; linarith only [hs' hl',ha])
    omega
  · intro hp
    have hlt : (t:ℝ)<100*w := by simpa using small 100 hp
    have H := natbound 276 (by push_cast; linarith only [hs,h100 hlt])
    omega

def choices81 (n : ℕ) := ((List.range n).map (·+1)).filter (fun k => decide (Nat.Coprime k 3))

theorem sixThree81 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p) :
    ∃ k : ℕ, t-3=Nat.gcd (t-3) (p-1)*k ∧ k ∈ choices81 53 ∧
      ((p:ℝ)<3^1000 → k ∈ choices81 50) ∧ ((p:ℝ)<3^100 → k ∈ choices81 45) := by
  obtain ⟨k,hk,hg,hc,ha,hb,hd⟩ := cubic81 h hpmin hca hm
  have hmem {n : ℕ} (h : k≤n) : k ∈ choices81 n := by
    refine List.mem_filter.mpr ⟨?_,decide_eq_true hc⟩
    exact List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by omega⟩
  exact ⟨k,hg,hmem (by omega),fun hp => hmem (by have := hb hp; omega),
    fun hp => hmem (by have := hd hp; omega)⟩

theorem counts81 : (choices81 53).length = 36 ∧ (choices81 50).length = 34 ∧
    (choices81 45).length = 30 := by decide +kernel

end Stage81
#print axioms Stage81.cubic81
#print axioms Stage81.sixThree81
#print axioms Stage81.counts81
