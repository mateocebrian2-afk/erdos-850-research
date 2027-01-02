import Main115
import Mathlib.FieldTheory.Finite.Basic

/-! No loss at odd auxiliary powers when the center can use the full
support of D. The initial modulus need not be prime or squarefree. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

private theorem powerLift116 {a b : ℤ} {m : ℕ} (h : a ≡ b [ZMOD (m:ℤ)]) (t : ℕ) :
    a^(m^t) ≡ b^(m^t) [ZMOD (↑(m^t:ℕ):ℤ)] := by
  have hh : a^(m^t) ≡ b^(m^t) [ZMOD (↑(m^(t+1):ℕ):ℤ)] := by
    induction t with
    | zero => simpa
    | succ t ih =>
      have h1 := Int.modEq_iff_dvd.mp ih
      have h2 := Int.modEq_iff_dvd.mp (h.pow (m^t))
      have h3 := mul_dvd_mul (dvd_geom_sum₂_self h2) h1
      rw [geom_sum₂_mul] at h3
      rw [Int.modEq_iff_dvd,pow_succ m (t+1),pow_succ m t,pow_mul,pow_mul]
      rw [Nat.cast_mul,mul_comm _ (m:ℤ)]
      exact h3
  exact hh.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (by omega)))

theorem oddLift116 {n D m s : ℕ} (hm : Odd m) (hc : D.Coprime m)
    (hs : n ≡ 1 [MOD s]) (hs' : D^2 ≡ 1 [MOD s]) (hd : m∣n+D)
    (h B : ℕ) : ∃ j : ℕ, B≤j ∧ n^(m^h)*D^(2*j) ≡ 1 [MOD s] ∧
       m^h ∣ n^(m^h)*D^(2*j)+D := by
  have hmo : Odd (m^h) := hm.pow
  obtain ⟨k,hk⟩ := (show Odd (m^h) from hmo)
  let L := (m^h).totient
  have hl : 0<L := Nat.totient_pos.mpr (by omega)
  let j := L*(k+B)-k
  have hkB := Nat.le_mul_of_pos_left (k+B) hl
  have hj : k+j=L*(k+B) := by unfold j;omega
  refine ⟨j,by omega,?_,?_⟩
  · rw [pow_mul]
    simpa only [one_pow,mul_one] using (hs.pow (m^h)).mul (hs'.pow j)
  have he : D^(m^h)*D^(2*j) ≡ D [MOD m^h] := by
    have hu := (Nat.ModEq.pow_totient (hc.pow_right h)).pow (2*(k+B))
    rw [←pow_mul,one_pow] at hu
    have eh : m^h+2*j=L*(2*(k+B))+1 := by rw [mul_left_comm,hk,←hj];ring
    rw [←pow_add,eh,pow_succ]
    simpa only [one_mul] using hu.mul_right D
  have ht : -(D:ℤ) ≡ (n:ℤ) [ZMOD (m:ℤ)] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add,←Nat.cast_add]
    exact Int.natCast_dvd_natCast.mpr hd
  have hh := powerLift116 ht h
  rw [hmo.neg_pow] at hh
  have h1 := hh.mul_right ((D:ℤ)^(2*j))
  rw [neg_mul] at h1
  have h2 : -(D:ℤ) ≡ ((n:ℤ)^(m^h)*(D:ℤ)^(2*j)) [ZMOD (↑(m^h:ℕ):ℤ)] := (Int.natCast_modEq_iff.mpr he).neg.symm.trans (by
    push_cast at h1 ⊢
    exact h1)
  rw [Int.modEq_iff_dvd,sub_neg_eq_add] at h2
  exact_mod_cast h2

end Stage116
