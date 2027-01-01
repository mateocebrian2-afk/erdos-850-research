import Plans81
import Caps80

namespace Stage81
open Cubic850 Stage77 Stage78 Stage79 Stage80 Real
set_option maxHeartbeats 2400000

/-- Smaller ceilings on the cubic branch. -/
theorem caps81 {p q a b c d t r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (he : w*log p=(t:ℝ)*log 3) (hm : scope80 p) :
    w<856 ∧ ((t:ℝ)<1000*w → w<789) ∧ ((t:ℝ)<100*w → w<716) := by
  obtain ⟨v,hb,ht,he',_⟩ := window77 h hpmin hca
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  have hev := mul_right_cancel₀ hp0.ne' (he'.trans he.symm)
  subst v
  have hw : 0<w := by
    have H := (show 0<(b:ℝ) by exact_mod_cast h.2.2.2.2.2.2.2.1)
    linarith only [H,hb]
  obtain ⟨_,_,_,_,_,h3,_⟩ := limits80 h hpmin hca he hm
  have hw' := h3 rfl
  obtain ⟨_,_,hd,_,hs⟩ := starting80 h hpmin hca hm
  have htop : w < 1642 := by linarith only [hw']
  have block {D : ℝ} (plan : ∃ L : ℝ, 1 ≤ L ∧ D ≤ (L-1)*w ∧ feasible80 t w L)
      (hdD : (d:ℝ)≤D) : False := by
    obtain ⟨L,hL,hcost,P⟩ := plan
    have H := (forced80 h hpmin hca hw he hL P).2
    linarith only [H,hcost,hdD,hw]
  have h100 : (t:ℝ)<100*w → w<716 := by
    intro ht'
    by_contra! hbad
    exact block (plan716v31 t w hbad hw'.le ht) (by
      have hh := tiny80 h hpmin hca hw he hd htop ht'
      norm_num at hh
      exact_mod_cast hh.le)
  have h1000 : (t:ℝ)<1000*w → w<789 := by
    intro ht'
    by_contra! hbad
    rcases lt_or_ge (t:ℝ) (100*w) with hl|hl
    · linarith only [hbad,h100 hl]
    exact block (plan789v100 t w hbad hw'.le hl) (by
      have hh := split80 h hpmin hca hw he hd htop ht'
      norm_num at hh
      exact_mod_cast hh.le)
  refine ⟨?_,h1000,h100⟩
  by_contra! hbad
  rcases lt_or_ge (t:ℝ) (1000*w) with hl|hl
  · linarith only [hbad,h1000 hl]
  exact block (plan856v1000 t w hbad hw'.le hl)
    (by have hh := hs (by decide)
        exact_mod_cast (show d≤1200000000000 by omega))

end Stage81
#print axioms Stage81.caps81
