import DirStrip89
import DirPade89
import Binaria20

namespace Stage89
open Real Cubic850 Stage80 Stage85 Stage87
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 50000
variable {p q a b c d t u r : ℕ} {w : ℝ}

/-- The factor 420 holds for the full height on the increasing strip. -/
private theorem dirPlan89 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hp : 40000 ≤ p) (hw : 266 ≤ w) (he : w*log p=(t:ℝ)*log 3) :
    420*w < log ((2:ℝ)^c*p^d+1)/log p := by
  have hw0 : 0<w := by linarith only [hw]
  have h9 := log_le_log (by norm_num : (0:ℝ)<3^9)
    (by exact_mod_cast ((by decide : (3:ℕ)^9 ≤ 40000).trans hp) : (3:ℝ)^9 ≤ p)
  rw [Real.log_pow] at h9
  push_cast at h9
  have h9t : 9*w ≤ t := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<log 3 by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left h9 hw0.le]
  rcases le_total w 6250 with h|h
  · exact dirHeight89 H hw0 he (by norm_num : (1:ℝ)≤420) (plan87 t w hw h h9t)
  have hcub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6250) h 3
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hcub] : 420 ≤ 32*w^3) hw0.le)
    (dirHeight89 H hw0 he (by linarith only [hcub] : (1:ℝ) ≤ 32*w^3)
      (reuse85 h (by linarith only [h9t,hw0])))

private theorem dirShort89 (hp : 40000 ≤ p)
    (hy : 2^c*p^d+1=3^t*q^u) (h : 3^t*q^u < (2^c)^2) (hc : c < 24576) :
    log ((2:ℝ)^c*p^d+1)/log p < 3216 := by
  have hv : (2:ℕ)^49152 < 40000^3216 := by decide +kernel
  have hi : 2^c*p^d+1 < p^3216 := by
    rw [hy]
    rw [←pow_mul] at h
    exact h.trans_le ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : c*2≤49152)).trans
      (hv.le.trans (Nat.pow_le_pow_left hp _)))
  have hp1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  apply (div_lt_iff₀ (log_pos hp1)).mpr
  have hh := log_lt_log (by positivity : 0 < (2:ℝ)^c*p^d+1)
    (by exact_mod_cast hi : (2:ℝ)^c*p^d+1 < p^3216)
  rw [log_pow] at hh
  simpa only [Nat.cast_ofNat] using hh

/-- This direct bound avoids the native search in the earlier full exclusion
    of the increasing orientation. No divisibility of u by three is needed. -/
theorem direct89 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hbd : b < d) (hac : a ≤ c) : b ≤ 132 ∧ d < 5092 ∧ u ≤ 535 ∧ b*u ≤ 9900 := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := id H
  obtain ⟨hr1,_,_,htc,_,_,_,_,hpq,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  obtain ⟨_,_,_,_,_,_,_,_,hdiv,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  obtain ⟨h40,h2p⟩ := dirStrip89 H hbd hac
  have hx' : 2^a*p^b+1=3*q := by simpa [hr1] using hx
  have hqle := post_balance850 h40 ha hac ht h2p hdiv hx'
  rw [Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  let w := (t:ℝ)*log 3/log p
  let z := log q/log p
  obtain ⟨hw,_,hbl,hdw,hbw,hY⟩ := norm_log850 h5 h11 (by omega) hu hpq hy hhalf
  rw [min_eq_left hbd.le] at hbw
  change (b:ℝ)<z at hbl
  change 2*(b:ℝ)<w at hbw
  change (d:ℝ)<w+u*z at hdw
  change log ((2:ℝ)^c*p^d+1)/log p = w+u*z at hY
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hz : z < (b:ℝ)+2 := by
    have hh := log_lt_log (by exact_mod_cast hq.pos : (0:ℝ)<q)
      (by exact_mod_cast hqle : (q:ℝ)<(p:ℝ)^(b+2))
    rw [log_pow] at hh
    push_cast at hh
    exact (div_lt_iff₀ hpl).mpr hh
  have h6' : (6:ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd hb h6
  have hz' : z ≤ 2*(b:ℝ) := by linarith only [hz,h6']
  have hz0 : 0<z := by linarith only [hbl,h6']
  have hu0 : 0<(u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have cases' :
      (w + u*z < 3216) ∨ (u < 15) ∨
      ((u:ℝ)*b < 5*w) ∨ (u < 76 ∧ d < (b+2)*38) := by
    rcases lt_or_ge (3^t*q^u) ((2^c)^2) with hh|hh
    · rcases lt_or_ge c 24576 with hl|hl
      · exact Or.inl (hY ▸ dirShort89 h40 hy hh hl)
      have h38 := binaria850 hp hq h5 h11 hl (by omega) hu ho htc hy.symm hh
      have h76 := hh.trans (Nat.pow_lt_pow_left h38 (by decide : 2 ≠ 0))
      rw [←pow_mul] at h76
      have hu' := (Nat.pow_lt_pow_iff_right hq.one_lt).mp
        ((Nat.le_mul_of_pos_left (q^u) (by positivity : 0<3^t)).trans_lt h76)
      have hpd : p^d < 2^c := by
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^c))
        rw [←sq]
        rw [←hy] at hh
        omega
      have hq38 := Nat.pow_lt_pow_left hqle (by decide : 38 ≠ 0)
      rw [←pow_mul] at hq38
      exact Or.inr (Or.inr (Or.inr ⟨hu',
        (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hpd.trans (h38.trans hq38))⟩))
    · rcases lt_or_ge u 15 with hl|hl
      · exact Or.inr (Or.inl hl)
      exact Or.inr (Or.inr (Or.inl (dirGap89 ⟨h40,h2p⟩ H hbd hac hl hh)))
  have hw' : w < 266 := by
    by_contra! h
    have hbig := dirPlan89 H h40 h he
    rw [hY] at hbig
    rcases cases' with hs|hs|hs|hs
    · linarith only [hbig,hs,h]
    · have h15 : (u:ℝ)<15 := by exact_mod_cast hs
      linarith only [hbig,h,mul_lt_mul_of_pos_right h15 hz0,hz',hbw]
    · linarith only [hbig,h,hs,mul_le_mul_of_nonneg_left hz' hu0.le]
    · have h76 : (u:ℝ)<76 := by exact_mod_cast hs.1
      linarith only [hbig,h,mul_lt_mul_of_pos_right h76 hz0,hz',hbw]
  have hb' : (b:ℝ) < 133 := by linarith only [hbw,hw']
  have hb'' : b<133 := by exact_mod_cast hb'
  refine ⟨by omega,?_⟩
  rcases cases' with hs|hs|hs|hs
  · have hd' : d < 3216 := by exact_mod_cast hdw.trans hs
    have hu' : (u:ℝ) < 536 := by
      change 0<w at hw
      linarith only [hs,hbl,h6',hw,mul_lt_mul_of_pos_left hbl hu0,
        mul_le_mul_of_nonneg_left h6' hu0.le]
    have hu'' : u < 536 := by exact_mod_cast hu'
    have hbu : b*u < 3216 := by
      exact_mod_cast (show (b:ℝ)*u < 3216 by
        linarith only [hs,hw,mul_lt_mul_of_pos_left hbl hu0])
    omega
  · have hu' : (u:ℝ)<15 := by exact_mod_cast hs
    have hd' : (d:ℝ)<5092 := by
      linarith only [hdw,hw',hz,hb',mul_lt_mul_of_pos_right hu' hz0]
    exact ⟨by exact_mod_cast hd', by omega, (Nat.mul_le_mul (by omega : b≤132) (by omega : u≤75))⟩
  · have hd' : (d:ℝ)<5092 := by
      linarith only [hdw,hw',hs,mul_le_mul_of_nonneg_left hz' hu0.le]
    have hu' : (u:ℝ)<536 := by
      linarith only [hs,hw',mul_le_mul_of_nonneg_left h6' hu0.le]
    have hu'' : u < 536 := by exact_mod_cast hu'
    have hbu : b*u < 1330 := by
      exact_mod_cast (show (b:ℝ)*u < 1330 by linarith only [hs,hw'])
    exact ⟨by exact_mod_cast hd',by omega,by omega⟩
  · exact ⟨by omega,by omega,Nat.mul_le_mul (by omega : b≤132) (by omega : u≤75)⟩

end Stage89
#print axioms Stage89.direct89
