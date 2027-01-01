import Pair80
import Dominant80

namespace Stage80
open Real
set_option maxHeartbeats 2100000

/-- Two nodes per row after the signed square root. The growth estimate
    controls absolute values even if successive rows have opposite signs. -/
theorem obstruction80 (p b d u m : ℕ) (x z R : ℤ)
    (hp : p.Prime) (hp8 : 8≤p) (hb : u+1≤b) (hu : 3≤u)
    (hd : d≤(2*m+1)*b) (hk : u*m+2 < d) (hdp : d<p)
    (hx : (p:ℤ)^b < x) (hz : (p:ℤ)^b < |z|) (hR : (p:ℤ)^b ∣ R-1)
    (hxR : R^2 ≡ x [ZMOD (p:ℤ)^d]) (hzR : R^u*z ≡ 1 [ZMOD (p:ℤ)^d])
    (hs : let K:=u*m+2
      (K:ℝ)*log 2 + K*log K + log (x:ℝ) + (m:ℝ)*log (|z|:ℝ) < d*log p) :
    False := by
  let K := u*m+2
  have hp0 := hp.pos
  have hk0 : 0<K := by unfold K; omega
  have ha (n : ℕ) (hn : n+1≤b) : (8:ℤ)*(K:ℤ)^n ≤ (p:ℤ)^b := by
    have H := Nat.mul_le_mul hp8 (Nat.pow_le_pow_left (show K≤p by unfold K; omega) n)
    rw [←pow_succ'] at H
    exact_mod_cast H.trans (Nat.pow_le_pow_right hp0 hn)
  have hnx : (4:ℤ)*(K:ℤ)^2 < x := by
    linarith only [ha 2 (by omega),hx,sq_nonneg (K:ℤ)]
  have hn := pair_ne_sharp80 u m x z hu hnx ((ha u hb).trans_lt hz)
  have H := pairDiv80 p b d u m x z R hp (by omega) hu hd hR hxR hzR
  have H' := Int.le_of_dvd (abs_pos.mpr hn) (show (p:ℤ)^d ∣ |pair80 u m x z| by
    rcases le_total 0 (pair80 u m x z) with he|he
    · rwa [abs_of_nonneg he]
    · rw [abs_of_nonpos he]; exact dvd_neg.mpr H)
  have h0 : (0:ℤ) < (p:ℤ)^b := by positivity
  have hx0 : 0<x := by omega
  have hz0 : 0 < |z| := by omega
  have hl := H'.trans (pairSize80 u m x z hu (by omega) (by omega))
  have hr : (p:ℝ)^d ≤ 2^K*(K:ℝ)^K*(x:ℝ)*(|z|:ℝ)^m := by exact_mod_cast hl
  have hzR0 : 0 < (|z|:ℝ) := by exact_mod_cast hz0
  have hxR0 : 0 < (x:ℝ) := by exact_mod_cast hx0
  have L := log_le_log (by positivity) hr
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow] at L
  exact (not_lt_of_ge L) hs

end Stage80

#print axioms Stage80.obstruction80
