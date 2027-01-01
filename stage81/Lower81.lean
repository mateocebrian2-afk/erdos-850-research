import Mass81
import Divides81
import Bezout81

namespace Stage81
open Real
set_option maxHeartbeats 2400000

/-- After normalization, only five natural logarithm units per row
    remain in the estimate of the interpolation coefficients. -/
theorem lower81 (p b c d s m : ℕ) (x z : ℤ)
    (hp : p.Prime) (hp8 : 8≤p) (hb : 6≤b) (hs : 0<s) (hs3 : s<3) (hc : Nat.Coprime s 3)
    (hm : 1000≤m) (hd : d≤(2*m+1)*b) (hk : 3*m+s < d) (hdp : d<p)
    (hx : (p:ℤ)^b < |x|) (hz : (p:ℤ)^b < |z|) (hx1 : (p:ℤ)^b ∣ x-1)
    (hz1 : (p:ℤ)^b ∣ z-1) (he : x^3*z^s=1+(2:ℤ)^c*p^d) :
    (d:ℝ)*log p ≤ 5*(m:ℝ)+log (|x|:ℝ)+(m:ℝ)*log (|z|:ℝ) := by
  have he' : x^3*z^s ≡ 1 [ZMOD (p:ℤ)^d] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,he,add_sub_cancel_left]
    exact dvd_mul_left _ _
  obtain ⟨R,hR,hxR,hzR⟩ := bezout81 3 s x z _ _ (by decide) hs hc hx1 hz1 he'
  have hcase : s=1 ∨ s=2 := by omega
  let K := 3*m+s
  have hp0 := hp.pos
  have hk0 : 0<K := by unfold K; omega
  have ha (n : ℕ) (hn : n+1≤b) : (8:ℤ)*(K:ℤ)^n ≤ (p:ℤ)^b := by
    have H := Nat.mul_le_mul hp8 (Nat.pow_le_pow_left (show K≤p by unfold K; omega) n)
    rw [←pow_succ'] at H
    exact_mod_cast H.trans (Nat.pow_le_pow_right hp0 hn)
  have hnx : (4:ℤ)*(K:ℤ)^2 < |x| := by
    linarith only [ha 2 (by omega),hx,sq_nonneg (K:ℤ)]
  have hn := pair_ne81 s m x z hcase hnx ((ha 3 (by omega)).trans_lt hz)
  obtain ⟨D,hD,hfac,H⟩ := normalizedDiv81 p b d s m x z R hp (by omega) hcase hd hR hxR hzR
  have H' := Int.le_of_dvd (abs_pos.mpr hn)
    (show (D:ℤ)*(p:ℤ)^d ∣ |pair81 s m x z| by
      rcases le_total 0 (pair81 s m x z) with he|he
      · rwa [abs_of_nonneg he]
      · rw [abs_of_nonpos he]; exact dvd_neg.mpr H)
  have h0 : (0:ℤ) < (p:ℤ)^b := by positivity
  have hx0 : 0 < |x| := by omega
  have hz0 : 0 < |z| := by omega
  have hl := H'.trans (pairSize81 s m x z hcase (by omega) (by omega))
  have hr : (D:ℝ)*(p:ℝ)^d ≤ 2^K*(K:ℝ)^(m+1)*(|x|:ℝ)*(|z|:ℝ)^m := by exact_mod_cast hl
  have hzR0 : 0 < (|z|:ℝ) := by exact_mod_cast hz0
  have hxR0 : 0 < (|x|:ℝ) := by exact_mod_cast hx0
  have L := log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Nat.cast_succ m] at L
  have hm' : (K:ℝ)*log 2 + (m+1:ℝ)*log K ≤ log D + 5*(m:ℝ) := mass81 s m D hcase hm hD hfac
  linarith only [L,hm']

end Stage81
#print axioms Stage81.lower81
