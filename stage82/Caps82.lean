import Plans82
import Caps81
import Transfer82

namespace Stage82
open Cubic850 Stage77 Stage78 Stage79 Stage80 Real
set_option maxHeartbeats 2400000

/-- Smaller ceilings on the cubic branch. -/
theorem caps82 {p q a b c d t r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (he : w*log p=(t:ℝ)*log 3) (hm : scope80 p) :
    w<720 ∧ ((t:ℝ)<1000*w → w<665) ∧ ((t:ℝ)<100*w → w<606) := by
  obtain ⟨v,hb,ht,he',_⟩ := window77 h hpmin hca
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  have hev := mul_right_cancel₀ hp0.ne' (he'.trans he.symm)
  subst v
  have hw : 0<w := by
    have H := (show 0<(b:ℝ) by exact_mod_cast h.2.2.2.2.2.2.2.1)
    linarith only [H,hb]
  have hw' := (Stage81.caps81 h hpmin hca he hm).1
  obtain ⟨_,_,hd,_,hs⟩ := starting80 h hpmin hca hm
  have htop : w < 1642 := by linarith only [hw']
  have block {D : ℝ} (plan : ∃ L : ℝ, 1 ≤ L ∧ D ≤ (L-1)*w ∧ feasible82 t w L)
      (hdD : (d:ℝ)≤D) : False := by
    obtain ⟨L,hL,hcost,P⟩ := plan
    have H := (forced82 h hpmin hca hw he hL P).2
    linarith only [H,hcost,hdD,hw]
  have h100 : (t:ℝ)<100*w → w<606 := by
    intro ht'
    by_contra! hbad
    exact block (plan606v31 t w hbad hw'.le ht) (by
      have hh := tiny80 h hpmin hca hw he hd htop ht'
      norm_num at hh
      exact_mod_cast hh.le)
  have h1000 : (t:ℝ)<1000*w → w<665 := by
    intro ht'
    by_contra! hbad
    rcases lt_or_ge (t:ℝ) (100*w) with hl|hl
    · linarith only [hbad,h100 hl]
    exact block (plan665v100 t w hbad hw'.le hl) (by
      have hh := split80 h hpmin hca hw he hd htop ht'
      norm_num at hh
      exact_mod_cast hh.le)
  refine ⟨?_,h1000,h100⟩
  by_contra! hbad
  rcases lt_or_ge (t:ℝ) (1000*w) with hl|hl
  · linarith only [hbad,h1000 hl]
  exact block (plan720v1000 t w hbad hw'.le hl)
    (by have hh := hs (by decide)
        exact_mod_cast (show d≤1200000000000 by omega))

end Stage82
#print axioms Stage82.caps82
