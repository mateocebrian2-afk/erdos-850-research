import TernaryLow67
import Parametros21

namespace Stage75
open Real Cubic850
set_option exponentiation.threshold 1100
set_option maxHeartbeats 0

/-- The right equation alone implies the ternary alternative.
Adapted from Cubic850.Baja23.salto, with closeLow67 to avoid
assuming an orientation of the two exponent pairs. -/
theorem ternary75 (p q c d t u : ℕ) (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq11 : 11≤q) (hu : 3≤u) (hcd : c.Coprime d) (hod : Odd d) (h3 : ¬3∣d)
    (hy : 2^c*p^d+1=3^t*q^u) : 3^t<p^1000 ∨ 3^(33*t)<q^u := by
  by_contra! h
  obtain ⟨hlow,hu'⟩ := h
  have h5 : 5≤p := by omega
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp1
  have h3' := log_pos (show (1:ℝ)<3 by norm_num)
  let w := (t:ℝ)*log 3/log p
  have he : w*log p = (t:ℝ)*log 3 := div_mul_cancel₀ _ (log_pos hp1).ne'
  have hw : 1000 ≤ w := by
    have hh := log_le_log (by positivity : 0 < (p:ℝ)^1000)
      (by exact_mod_cast hlow : (p:ℝ)^1000 ≤ 3^t)
    rw [log_pow,log_pow] at hh
    apply (le_div_iff₀ (log_pos hp1)).mpr
    simpa only [Nat.cast_ofNat] using hh
  have hl : (t:ℝ)*log 3 < c*log 2 + d*log p := by
    have hu : 3 ≤ q^u := (show 3 ≤ q by omega).trans
      (by simpa using Nat.pow_le_pow_right (by omega : 0<q) (by omega : 1 ≤ u))
    have h : 3^t < 2^c*p^d := by
      have hh := Nat.mul_le_mul_left (3^t) hu
      rw [←hy] at hh
      have : 0 < (3:ℕ)^t := by positivity
      omega
    rw [←log_pow,←log_pow,←log_pow,←log_mul (by positivity) (by positivity)]
    exact Real.log_lt_log (by positivity) (by exact_mod_cast h)

  have h9 : 9*w ≤ t := by
    have h' : (3:ℝ)^9 ≤ p := by exact_mod_cast (show 3^9 ≤ p by omega)
    have h'' := log_le_log (by norm_num : (0:ℝ) < 3^9) h'
    rw [log_pow] at h''
    push_cast at h''
    apply le_of_mul_le_mul_right _ h3'
    linarith only [he,mul_le_mul_of_nonneg_left h'' (show 0 ≤ w by linarith only [hw])]
  have ht : 1000 ≤ t := by exact_mod_cast (show (1000:ℝ) ≤ t by linarith only [h9,hw])
  have hz' : 2^c*p^d ≤ 3^(34*t) := by
    have hh := Nat.mul_le_mul_left (3^t) hu'
    rw [←hy,←pow_add,show t+33*t=34*t by omega] at hh
    omega
  obtain ⟨B,hb,ho,h'⟩ := signedLow67 hy hod hp h5
  apply closeLow67 hb ho h3 hod hcd h' (by linarith only [hw]) h5 (by omega) (by norm_num : (1:ℝ) ≤ 34) he hl _
    (pequenoAbierto21 hw h9)
  rw [←log_pow,←log_pow,←log_mul (by positivity) (by positivity),
    show (34:ℝ)*t = ↑(34*t:ℕ) by push_cast; rfl,←log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hz')

end Stage75
#print axioms Stage75.ternary75
