import Caps80
import FinePlans80

namespace Stage80
open Cubic850 Stage77 Stage78 Stage79 Real
set_option maxHeartbeats 3200000

theorem finer80 {p q a b c d t u r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (he : w*log p=(t:ℝ)*log 3) (hm : scope80 p) (hu : u≤279) :
    (u≤7 → w<940) ∧ (u≤61 → w<1040) ∧ (u≤123 → w<1080) ∧
    (u≤211 → w<1110) ∧ (u≤211 → (t:ℝ)<1000*w → w<1080) := by
  obtain ⟨_,h279,_,h21,_⟩ := limits80 h hpmin hca he hm
  have hw1128 := h279 hu
  obtain ⟨z,hwz,htz,hz,_⟩ := window77 h hpmin hca
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  have hzw := mul_right_cancel₀ hp0.ne' (hz.trans he.symm)
  subst z
  have hb : 0 < (b:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,hb,_⟩ := h
    exact_mod_cast hb
  have hw : 0<w := by linarith only [hwz,hb]
  obtain ⟨_,_,hd,hdu,_⟩ := starting80 h hpmin hca hm
  have hw' : w<1642 := by linarith only [hw1128]
  have block {D : ℝ} (plan : ∃ L : ℝ, 1 ≤ L ∧ D ≤ (L-1)*w ∧ feasible80 t w L)
      (hdD : (d:ℝ)≤D) : False := by
    obtain ⟨L,hL,hcost,P⟩ := plan
    have H := (forced80 h hpmin hca hw he hL P).2
    linarith only [H,hcost,hdD,hw]
  have small := split80 h hpmin hca hw he hd hw'
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hu'
    have hur : (u:ℝ)≤7 := by exact_mod_cast hu'
    have hw1000 := h21 (by omega)
    by_contra! hbad
    rcases lt_or_ge (t:ℝ) (1000*w) with hs|hs
    · exact block (plan940v31 t w hbad hw1000.le htz) (by linarith only [hur,small hs])
    · exact block (plan940v1000 t w hbad hw1000.le hs) (by linarith only [hur,hdu])
  · intro hu'
    have hur : (u:ℝ)≤61 := by exact_mod_cast hu'
    by_contra! hbad
    rcases lt_or_ge (t:ℝ) (1000*w) with hs|hs
    · exact block (plan1040v31 t w hbad hw1128.le htz) (by linarith only [hur,small hs])
    · exact block (plan1040v1000 t w hbad hw1128.le hs) (by linarith only [hur,hdu])
  · intro hu'
    have hur : (u:ℝ)≤123 := by exact_mod_cast hu'
    by_contra! hbad
    rcases lt_or_ge (t:ℝ) (1000*w) with hs|hs
    · exact block (plan1080v31 t w hbad hw1128.le htz) (by linarith only [hur,small hs])
    · exact block (plan1080v1000 t w hbad hw1128.le hs) (by linarith only [hur,hdu])
  · intro hu'
    have hur : (u:ℝ)≤211 := by exact_mod_cast hu'
    by_contra! hbad
    rcases lt_or_ge (t:ℝ) (1000*w) with hs|hs
    · exact block (plan1110v31 t w hbad hw1128.le htz) (by linarith only [hur,small hs])
    · exact block (plan1110v1000 t w hbad hw1128.le hs) (by linarith only [hur,hdu])
  · intro hu' hs
    have hur : (u:ℝ)≤211 := by exact_mod_cast hu'
    by_contra! hbad
    exact block (plan1080v31 t w hbad hw1128.le htz) (by linarith only [hur,small hs])

end Stage80

#print axioms Stage80.finer80
