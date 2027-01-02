import Main115
import Mathlib.FieldTheory.Finite.Basic

/-! CRT for exponents at a modulus with a saturated prime-power part.
This keeps the supported power unchanged there, even for a nonunit base. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

private theorem reducePair116 {b r M : ℕ} (h : b^r ≡ 1 [MOD M]) (i : ℕ) :
    b^i ≡ b^(i%r) [MOD M] := by
  have hh := h.pow (i/r)
  rw [←pow_mul,one_pow] at hh
  have h1 := hh.mul_left (b^(i%r))
  rwa [←pow_add,Nat.mod_add_div,mul_one] at h1

private theorem residuePair116 {b r M i j : ℕ} (h : b^r ≡ 1 [MOD M])
    (hi : i ≡ j [MOD r]) : b^i ≡ b^j [MOD M] := by
  unfold Nat.ModEq at hi
  exact (reducePair116 h i).trans (by rw [hi];exact (reducePair116 h j).symm)

theorem patchPair116 {P b r s n i a l M : ℕ} (hP : 0 < P) (ha : 0 < a) (hl : 0 < l)
    (hprod : P=b^r*s) (hunit : b.Coprime s)
    (hprime : P.Coprime l) (hφ : P.totient.Coprime l)
    (hord : b^(a*l) ≡ 1 [MOD M]) (hi : a ∣ i) (hpos : 0 < i) (hbig : r*n ≤ i)
    (j : ℕ) : ∃ k : ℕ, 0 < k ∧ b^k ≡ b^i [MOD P^n] ∧ b^k ≡ (b^a)^j [MOD M] := by
  let L := P.totient * P^n
  have hL : 0 < L := Nat.mul_pos (Nat.totient_pos.mpr hP) (pow_pos hP n)
  have hc : L.Coprime l := hφ.mul_left (hprime.pow_left n)
  have hs : s ∣ P := by rw [hprod];exact dvd_mul_left _ _
  have he : b^P.totient ≡ 1 [MOD s] := by
    obtain ⟨c,hc'⟩ := Nat.totient_dvd_of_dvd hs
    rw [hc',pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hunit).pow c
  have hn : b^L ≡ 1 [MOD s^n] := by
    unfold L
    rw [pow_mul]
    exact neutralProbe113 he (pow_dvd_pow_of_dvd hs _)
  obtain ⟨z,hz,hj⟩ := Nat.chineseRemainder hc (i/a) j
  let w := z + L*l*i
  have hw : w ≡ z [MOD L*l] := by
    simpa only [add_zero] using ((dvd_mul_right (L*l) i).modEq_zero_nat.add_left z)
  have hle : i ≤ a*w := by
    exact (Nat.le_mul_of_pos_left i (Nat.mul_pos hL hl)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left w ha))
  have hn' : a*w ≡ i [MOD L] := by
    simpa only [Nat.mul_div_cancel' hi] using
      (((hw.of_dvd (dvd_mul_right _ _)).trans hz).mul_left a)
  refine ⟨a*w,hpos.trans_le hle,?_,?_⟩
  · rw [hprod,mul_pow,←pow_mul]
    apply (Nat.modEq_and_modEq_iff_modEq_mul ((hunit.pow_left _).pow_right _)).mp
    exact ⟨(pow_dvd_pow b (hbig.trans hle)).modEq_zero_nat.trans
      (pow_dvd_pow b hbig).modEq_zero_nat.symm,residuePair116 hn hn'⟩
  rw [←pow_mul]
  exact residuePair116 hord (((hw.of_dvd (dvd_mul_left _ _)).trans hj).mul_left' a)

end Stage116
