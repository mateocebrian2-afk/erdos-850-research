import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Conversion from a real two-logarithm estimate to an integer inequality.
The analytic input is stated as a proposition and passed explicitly. -/
namespace Stage100
set_option maxHeartbeats 1500000

/-- Rational special case of Laurent–Mignotte–Nesterenko for bases 2 and B.
The logarithmic height bounds are 1 and log B, and the degree is 1. -/
def lmn100 : Prop :=
  ∀ B N k : ℕ, 5 ≤ B → Odd B → 0 < N → 0 < k → B^k < 2^N →
    -24.34 * (max (Real.log ((N:ℝ) / Real.log B + k) + 0.14) 21)^2 * Real.log B <
      Real.log ((N:ℝ) * Real.log 2 - k * Real.log B)

private theorem paramBound100 {B N k d n : ℕ} (hB : 5 ≤ B) (hN : 0 < N)
    (hn : 2^N ≤ B^d) (hd : k ≤ d) (hnd : d < 2^(n+1)) :
    max (Real.log ((N:ℝ) / Real.log B + k) + 0.14) 21 ≤ (↑(max 21 (n+4)) : ℝ) := by
  have hb : (1:ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hl := Real.log_pos hb
  have half : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hN' : (N:ℝ) / Real.log B ≤ 2*d := by
    have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^N)
      (show (2:ℝ)^N ≤ (B:ℝ)^d by exact_mod_cast hn)
    rw [Real.log_pow,Real.log_pow] at h
    apply (div_le_iff₀ hl).mpr
    linarith only [h, mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) N)]
  have he : (N:ℝ) / Real.log B + k ≤ 3 * (2:ℝ)^(n+1) := by
    have hke : (k:ℝ) ≤ d := by exact_mod_cast hd
    have hde : (d:ℝ) < (2:ℝ)^(n+1) := by exact_mod_cast hnd
    linarith only [hN',hke,hde]
  have hu := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_add_one] at hu
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  apply max_le
  · have hm : (n:ℝ)+4 ≤ (↑(max 21 (n+4)) : ℝ) := by
      exact_mod_cast (le_max_right 21 (n+4))
    linarith only [hu,h3,hm,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (n:ℝ)+1)]
  exact_mod_cast le_max_left 21 (n+4)

theorem logInput100 {B N k d n : ℕ} (hl : lmn100) (hB : 5 ≤ B) (ho : Odd B)
    (hN : 0 < N) (hk : 0 < k) (ht : B^k < 2^N) (hn : 2^N ≤ B^d)
    (hd : k ≤ d) (hnd : d < 2^(n+1)) :
    B^k < B^(25*(max 21 (n+4))^2) * (2^N-B^k) := by
  have hb : (1:ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hb0 : (0:ℝ) < B := by linarith
  have hlb := Real.log_pos hb
  have ht' : (B:ℝ)^k < (2:ℝ)^N := by exact_mod_cast ht
  have hpos : 0 < (N:ℝ) * Real.log 2 - k * Real.log B := by
    have h := Real.log_lt_log (by positivity) ht'
    rw [Real.log_pow, Real.log_pow] at h
    exact sub_pos.mpr h
  have hub : (N:ℝ) * Real.log 2 - k * Real.log B ≤
      ((2:ℝ)^N - (B:ℝ)^k) / (B:ℝ)^k := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (2:ℝ)^N / (B:ℝ)^k)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    rwa [sub_div, div_self (by positivity : (B:ℝ)^k ≠ 0)]
  have hup := Real.log_le_log hpos hub
  rw [Real.log_div (sub_pos.mpr ht').ne' (by positivity)] at hup
  let m := max 21 (n+4)
  let t := max (Real.log ((N:ℝ) / Real.log B + k) + 0.14) 21
  have htm : t ≤ (m:ℝ) := paramBound100 hB hN hn hd hnd
  have ht0 : 0 ≤ t := le_trans (by norm_num : (0:ℝ) ≤ 21) (le_max_right _ _)
  have hcoef : 24.34 * t^2 * Real.log B ≤ (↑(25*m^2 : ℕ) : ℝ) * Real.log B := by
    apply mul_le_mul_of_nonneg_right _ hlb.le
    push_cast
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ ht0 htm 2) (sq_nonneg t) (by norm_num)
  have hlow : -24.34 * t^2 * Real.log B <
      Real.log ((N:ℝ) * Real.log 2 - k * Real.log B) := hl B N k hB ho hN hk ht
  have hgoal : (B:ℝ)^k < (B:ℝ)^(25*m^2) * ((2:ℝ)^N - (B:ℝ)^k) := by
    apply (Real.log_lt_log_iff (by positivity) (mul_pos (by positivity) (sub_pos.mpr ht'))).mp
    rw [Real.log_mul (by positivity) (sub_pos.mpr ht').ne',Real.log_pow (B:ℝ) (25*m^2)]
    linarith only [hlow,hup,hcoef]
  have hh : (B:ℝ)^k < (B:ℝ)^(25*m^2) * (↑(2^N-B^k : ℕ) : ℝ) := by
    rw [Nat.cast_sub ht.le]
    push_cast
    exact hgoal
  exact_mod_cast hh

end Stage100
