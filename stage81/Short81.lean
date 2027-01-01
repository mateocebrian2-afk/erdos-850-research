import Caps81
import Growth77

namespace Stage81
open Cubic850 Stage77 Stage78 Stage79 Stage80 Real
set_option maxHeartbeats 2600000

theorem short81 {p q a b c d t u r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (he : w*log p=(t:ℝ)*log 3) (hm : scope80 p) :
    (d≤17000000 → w<400) ∧ (d≤69696 → w<264) ∧
    (d≤5544 → w<168) ∧ (d≤2880 → w<144) := by
  obtain ⟨v,hb,ht,he',hl,_⟩ := window77 h hpmin hca
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  have hev := mul_right_cancel₀ hp0.ne' (he'.trans he.symm)
  subst v
  have hw : 0<w := by
    have H := (show 0<(b:ℝ) by exact_mod_cast h.2.2.2.2.2.2.2.1)
    linarith only [hb,H]
  have hcrit (h144 : 144≤w) : (multiplier77 w-1)*w < (d:ℝ) := by
    have h84 : 84≤w := by linarith
    obtain ⟨L,hL,P⟩ := planAbove77 t w h84 ht
    have H := noPlan77 h hw he hl ((multiplierMin77 h84).trans hL) P
    have hc := absorption78 h hpmin hca
    have hc' : ((t-u:ℕ):ℝ)*log 3 ≤ (t:ℝ)*log 3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t u) (by positivity)
    rw [mul_assoc, ←he] at H
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [H,hc,hc',he,mul_le_mul_of_nonneg_right hL (mul_pos hw hp0).le,
      mul_pos hw hp0]
  have exc (x D : ℝ) (hx : 144≤x) (hx' : D≤(multiplier77 x-1)*x)
      (hd : (d:ℝ)≤D) : w<x := by
    by_contra! hbad
    have h84 : 84≤x := by linarith
    have HH := mul_le_mul (sub_le_sub (multiplierMono77 h84 hbad) (le_refl (1:ℝ))) hbad
      (by linarith only [hx]) (sub_nonneg.mpr (multiplierMin77 (h84.trans hbad)))
    exact (not_lt_of_ge (hd.trans (hx'.trans HH))) (hcrit (hx.trans hbad))
  refine ⟨?_,fun hd => exc 264 69696 (by norm_num) (by norm_num [multiplier77])
    (by exact_mod_cast hd),fun hd => exc 168 5544 (by norm_num) (by norm_num [multiplier77])
    (by exact_mod_cast hd),fun hd => exc 144 2880 (by norm_num) (by norm_num [multiplier77])
    (by exact_mod_cast hd)⟩
  intro hd
  have h450 := (limits80 h hpmin hca he hm).2.2.2.2.2.2 hd
  by_contra! hbad
  obtain ⟨L,hL,hcost,P⟩ := plan400v31 t w hbad h450.le ht
  have HH := (forced80 h hpmin hca hw he hL P).2
  linarith only [HH,hcost,hw,show (d:ℝ)≤17000000 by exact_mod_cast hd]

end Stage81
#print axioms Stage81.short81
