import Forms87
import Sharp87
import SmallPrime87
import Height87

namespace Stage87
open Real
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1900

theorem height87 {n : ℕ} (hn : 300 ≤ n) (s : Bool) :
    |(H n s:ℝ)| ≤ exp (6.306*(n:ℝ)) := by
  have hg : (n:ℝ)/5 ≤ log (G n) := by
    rcases lt_or_ge n (10^5) with h|h
    · exact log_window_small hn h
    · have h' : 0.225*(n:ℝ) ≤ log (G n) := log_window_sharp h
      linarith only [h', Nat.cast_nonneg (α:=ℝ) n]
  apply normalized87 hn hg
  cases s
  · exact heightB87 n
  · exact heightA87 n

/-- Neither residue class of t admits a root of this size. No primality
    assumption is made on q or M. -/
theorem cubic87 {c M t q : ℕ} (hc : 4200 ≤ c) (hm : M^50 ≤ 2^c ∨ (21000 ≤ c ∧ M^22 ≤ 2^c))
    (ht : t.Coprime 3) (hq : 0 < q) (he : 2^c*M+1 = 3^t*q^3) : False := by
  let y := 3^(t/3)*q
  have hy : 0 < y := by unfold y; positivity
  have hy3 : 0 < y^3 := by positivity
  have hh : ∀ n : ℕ, 300 ≤ n → ∀ s, |(H n s:ℝ)| ≤ exp (6.306*(n:ℝ)) :=
    fun n h => height87 h
  have hnt := Nat.prime_three.coprime_iff_not_dvd.mp ht.symm
  have e : 2^c*M+1 = 3^(t%3)*y^3 := by
    unfold y
    rw [he,mul_pow,←pow_mul,←mul_assoc,←pow_add]
    congr 2
    omega
  rcases (show t%3=1 ∨ t%3=2 by omega) with hr | hr
  · rw [hr,pow_one] at e
    have ed : (3:ℤ)*y^3 ≡ 1 [ZMOD (2:ℤ)^c] := by
      have ez : (2:ℤ)^c*M+1 = 3*(y:ℤ)^3 := by exact_mod_cast e
      rw [←ez]
      exact Int.modEq_iff_dvd.mpr ⟨-(M:ℤ),by ring⟩
    refine incompatible87 (u:=y) (v:=1) hc hy (by omega) hm hy (by omega) (by omega) hh ?_
    intro n hk
    simpa using H_inverse (n:=n) (by omega) hk ed
  · rw [hr,show (3:ℕ)^2=9 by decide] at e
    have ed : (-3*(y:ℤ))^3 ≡ -3 [ZMOD (2:ℤ)^c] := by
      have ez : (2:ℤ)^c*M+1 = 9*(y:ℤ)^3 := by exact_mod_cast e
      exact Int.modEq_iff_dvd.mpr ⟨3*(M:ℤ),by linear_combination -3*ez⟩
    refine incompatible87 (u:=1) (v:=3*y) hc hy (by omega) hm (by decide)
      (by omega) (by omega) hh ?_
    intro n hk
    simpa [sub_eq_add_neg] using H_direct (n:=n) (by omega) hk ed

/-- Elementary comparison separating off p^d with no additive loss. -/
theorem growth87 {p q b d c t : ℕ} (hp : 0 < p) (hdb : d ≤ 3*b)
    (hpq : p^b < q) (hy : 2^c*p^d+1=3^t*q^3) : p^(3*b-d) ≤ 2^c := by
  have hl : p^(3*b) < 3^t*q^3 := by
    rw [mul_comm 3 b, pow_mul]
    exact (Nat.pow_lt_pow_left hpq (by decide : 3 ≠ 0)).trans_le
      (Nat.le_mul_of_pos_left _ (by positivity))
  rw [←hy] at hl
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < p^d)
  rw [←pow_add,Nat.sub_add_cancel hdb]
  omega

/-- This covers in particular the large ratio from stage 86. -/
theorem large87 {p q b d c t : ℕ} (hp : 5 ≤ p) (ht : t.Coprime 3)
    (hb : 630 ≤ b) (hbd : 17*d ≤ b)
    (hpq : p^b < q) (hy : 2^c*p^d+1=3^t*q^3) : False := by
  have h := growth87 (by omega) (by omega) hpq hy
  have hm : (p^d)^50 ≤ 2^c := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by omega : d*50 ≤ 3*b-d)).trans h
  have h2 : (2:ℕ)^(23*185) ≤ 2^c := by
    rw [pow_mul]
    have hlo : (2:ℕ)^23 ≤ p^10 :=
      (show (2:ℕ)^23 ≤ 5^10 by decide).trans (Nat.pow_le_pow_left hp _)
    refine (Nat.pow_le_pow_left hlo _).trans ?_
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by omega : 10*185 ≤ 3*b-d)).trans h
  have hc := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h2
  exact cubic87 (by omega) (Or.inl hm) ht (by omega) hy

end Stage87
#print axioms Stage87.cubic87
#print axioms Stage87.large87
