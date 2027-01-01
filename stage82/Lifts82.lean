import Large82
import Normalized82

namespace Stage82
open Cubic850 Stage78 Stage79 Stage80 Real
set_option maxHeartbeats 2600000

/-- External finite checks by lift82.cpp. Only L=19 needs the
    additional factor two in its field modulus. -/
def lifts82 : Prop :=
  Check82 2162160 (fun A _ _ U => A=1 → U%720720=720718) ∧
  Check82 2827440 (fun A _ _ U => A=1 → U%55440=55438 → U%17=15) ∧
  Check82 6320160 (fun A _ _ U => A=1 → U%55440=55438 → U%19=17) ∧
  Check82 3825360 (fun A _ _ U => A=1 → U%55440=55438 → U%23=21)

/-- The four field tests are used separately before combining residues. -/
theorem progression82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (ha : a%6=1) (hl : lifts82) :
    5354228880 ∣ t-1 ∧ 5354228881 ≤ t := by
  obtain ⟨hl13,hl17,hl19,hl23⟩ := hl
  have h13 := applyCheck82 h hpmin (by decide) (by decide) hl13 ha
  have h17 := applyCheck82 h hpmin (by decide) (by decide) hl17 ha
  have h19 := applyCheck82 h hpmin (by decide) (by decide) hl19 ha
  have h23 := applyCheck82 h hpmin (by decide) (by decide) hl23 ha
  rw [Nat.mod_mod_of_dvd _ (show 720720∣2162160 by decide)] at h13
  rw [Nat.mod_mod_of_dvd _ (show 55440∣2827440 by decide),
      Nat.mod_mod_of_dvd _ (show 17∣2827440 by decide)] at h17
  rw [Nat.mod_mod_of_dvd _ (show 55440∣6320160 by decide),
      Nat.mod_mod_of_dvd _ (show 19∣6320160 by decide)] at h19
  rw [Nat.mod_mod_of_dvd _ (show 55440∣3825360 by decide),
      Nat.mod_mod_of_dvd _ (show 23∣3825360 by decide)] at h23
  have hu : (t-3)%55440=55438 := by
    rw [←Nat.mod_mod_of_dvd _ (show 55440∣720720 by decide), h13]
  have ht : 3≤t := le_trans (by decide : 3 ≤ 2*3) (le_of_lt h.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have move (n : ℕ) (hn : (t-3)%n+2=n) : n∣t-1 := by
    rw [show t-1=t-3+2 by clear * - ht; omega, Nat.dvd_iff_mod_eq_zero,←Nat.mod_add_mod,hn,Nat.mod_self]
  have d13 : 720720∣t-1 := move _ (by rw [h13])
  have d17 : 17∣t-1 := move _ (by rw [h17 hu])
  have d19 : 19∣t-1 := move _ (by rw [h19 hu])
  have d23 : 23∣t-1 := move _ (by rw [h23 hu])
  have e17 := (show Nat.Coprime 720720 17 by decide).mul_dvd_of_dvd_of_dvd d13 d17
  have e19 := (show Nat.Coprime (720720*17) 19 by decide).mul_dvd_of_dvd_of_dvd e17 d19
  have e23 := (show Nat.Coprime (720720*17*19) 23 by decide).mul_dvd_of_dvd_of_dvd e19 d23
  have hlower : 5354228880 ≤ t-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt (by exact lt_of_lt_of_le (by decide : 1<3) ht)) e23
  exact ⟨e23,by clear * - hlower; omega⟩

/-- A direct logarithmic comparison, independent of the finite checks
    and of any external logarithmic forms estimate. -/
theorem million82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (ht : 5354228881 ≤ t) : 3^1000000 < p := by
  have hp0 : 0<(p:ℝ) := by exact_mod_cast h.1.pos
  by_contra! hsmall
  have hpL := primeLog79 hpmin
  have hp1 : 0<log p := by linarith only [hpL]
  have hP := log_le_log hp0 (Nat.cast_le.mpr hsmall)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hP
  rw [Real.log_pow] at hP
  push_cast at hP
  have hPP := log_le_log hp1 (show log p≤(2:ℝ)^21 by
    linarith only [hP,logThreeUpper78])
  rw [Real.log_pow] at hPP
  push_cast at hPP
  have hm : max 1296 ((20+3.45*log (log p))^2) ≤ 5000 := by
    apply max_le (by norm_num)
    have hpos := Real.log_nonneg (show 1≤log p by linarith only [hpL])
    have hle : 20+3.45*log (log p) ≤ 70.7 := by linarith only [hPP,log_two_lt_d9]
    exact (pow_le_pow_left₀ (by positivity) hle 2).trans (by norm_num)
  have HH := (shift80 h hpmin hca).1.trans_le (mul_le_mul_of_nonneg_right hm hp1.le)
  have hbig := mul_le_mul_of_nonneg_right (show (5354228881:ℝ)≤t by exact_mod_cast ht)
    (log_pos (by norm_num : (1:ℝ)<3)).le
  linarith only [hbig,HH,hP,log_pos (by norm_num : (1:ℝ)<3)]

/-- No Matveev premise is needed for the first bound. -/
theorem screenedLarge82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hs : screen82) (hl : lifts82) :
    5354228880 ∣ t-1 ∧ 3^1000000 < p ∧ (scope80 p → 3^7436429 < p) := by
  obtain ⟨hd,ht⟩ := progression82 h hpmin (baseResidues82 h hpmin hs).1 hl
  exact ⟨hd,million82 h hpmin hca ht,fun hm => largeFrom82 h hpmin hca hm (by exact le_trans (by decide : 720*7436429≤5354228881) ht)⟩

end Stage82
#print axioms Stage82.progression82
#print axioms Stage82.million82
#print axioms Stage82.screenedLarge82
