import Range80
import Plans80
import Transfer80
import Split80

namespace Stage80
open Cubic850 Stage77 Stage78 Stage79 Real
set_option maxHeartbeats 3200000

theorem limits80 {p q a b c d t u r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (he : w*log p=(t:ℝ)*log 3) (hm : scope80 p) :
    w < 1248 ∧ (u≤279 → w<1128) ∧ (u≤279 → (t:ℝ)<100*w → w<970) ∧
    (u≤21 → w<1000) ∧ (u≤5 → w<900) ∧ (u=3 → w<864) ∧
    (d≤17000000 → w<450) := by
  obtain ⟨z,hwz,htz,hz,_⟩ := window77 h hpmin hca
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  have hzw := mul_right_cancel₀ hp0.ne' (hz.trans he.symm)
  subst z
  have hb : 0 < (b:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,hb,_⟩ := h
    exact_mod_cast hb
  have hw : 0<w := by linarith only [hwz,hb]
  obtain ⟨htop,hu,hd,hdu,hs15⟩ := starting80 h hpmin hca hm
  have hw' : w<1642 := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    rw [he]
    exact htop
  have block {D : ℝ} (plan : ∃ L : ℝ, 1 ≤ L ∧ D ≤ (L-1)*w ∧ feasible80 t w L)
      (hdD : (d:ℝ)≤D) : False := by
    obtain ⟨L,hL,hcost,P⟩ := plan
    have H := (forced80 h hpmin hca hw he hL P).2
    linarith only [H,hcost,hdD,hw]
  have small := split80 h hpmin hca hw he hd hw'
  have hg : w<1248 := by
    by_contra! hbad
    rcases lt_or_ge (t:ℝ) (1000*w) with hs|hs
    · exact block (plan1248v31 t w hbad hw'.le htz)
        (by linarith only [small hs,show (u:ℝ)≤1499 by exact_mod_cast hu])
    · exact block (plan1248v1000 t w hbad hw'.le hs) (by exact_mod_cast hd.le)
  have hc : u≤279 → w<1128 := by
    intro hu'
    have hur : (u:ℝ)≤279 := by exact_mod_cast hu'
    by_contra! hbad
    rcases lt_or_ge (t:ℝ) (1000*w) with hs|hs
    · rcases le_total w 1170 with hh|hh
      · exact block (plan1128v31 t w hbad hh htz) (by linarith only [hur,small hs])
      · exact block (plan1170v31 t w hh hg.le htz) (by linarith only [hur,small hs])
    · rcases le_total w 1170 with hh|hh
      · exact block (plan1128v1000 t w hbad hh hs) (by linarith only [hur,hdu])
      · exact block (plan1170v1000 t w hh hg.le hs) (by linarith only [hur,hdu])
  have h21 : u≤21 → w<1000 := by
    intro hu'
    have hur : (u:ℝ)≤21 := by exact_mod_cast hu'
    by_contra! hbad
    rcases lt_or_ge (t:ℝ) (1000*w) with hs|hs
    · exact block (plan1000v31 t w hbad hg.le htz) (by linarith only [hur,small hs])
    · exact block (plan1000v1000 t w hbad hg.le hs) (by linarith only [hur,hdu])
  have h5 : u≤5 → w<900 := by
    intro hu'
    have hur : (u:ℝ)≤5 := by exact_mod_cast hu'
    have hw1 := h21 (by omega)
    by_contra! hbad
    rcases lt_or_ge (t:ℝ) (1000*w) with hs|hs
    · exact block (plan900v31 t w hbad hw1.le htz) (by linarith only [hur,small hs])
    · exact block (plan900v1000 t w hbad hw1.le hs) (by linarith only [hur,hdu])
  refine ⟨hg,hc,?_,h21,h5,?_,?_⟩
  · intro hu' ht
    by_contra! hbad
    exact block (plan970v31 t w hbad (hc hu').le htz) (by
      linarith only [tiny80 h hpmin hca hw he hd hw' ht,show (u:ℝ)≤279 by exact_mod_cast hu'])
  · intro hu'
    have hur : (u:ℝ)=3 := by exact_mod_cast hu'
    have hw1 := h5 (by omega)
    by_contra! hbad
    rcases lt_or_ge (t:ℝ) (1000*w) with hs|hs
    · exact block (plan864v31 t w hbad hw1.le htz) (by linarith only [hur,small hs])
    · have hdeg := hs15 (by omega)
      rw [hu'] at hdeg
      exact block (plan864v1000 t w hbad hw1.le hs)
        (by exact_mod_cast (show d≤1200000000000 by omega))
  · intro hdeg
    by_contra! hbad
    exact block (plan450v31 t w hbad hw'.le htz) (by exact_mod_cast hdeg)

end Stage80

#print axioms Stage80.limits80
