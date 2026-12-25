import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Int.Basic

/-!
# Størmer's theorem for the Pell equation

If `x ^ 2 - d * y ^ 2 = 1` with `x, y > 0` and every prime factor of `y` divides `d`, then
`(x, y)` is the fundamental solution. We follow the proof in M. Klazar's note on Størmer's
theorem (Theorem 2 there): write the solution as `a₁ ^ m`, take a prime `p ∣ m`, and show that
`c_p = y(a₁ ^ p) / y(a₁)` would be a power of `p`, which is impossible for `p = 2`, `p = 3` and
`p ≥ 5`.

The consequence used for Erdős 850 is `pell_x_unique_of_dvd`: two positive solutions whose
`y`-coordinates have all their prime factors in `d` have the same `x`.
-/

namespace Erdos850.Stormer

open Pell

/-- `(a + t) ^ n = A n + C n * t` when `t ^ 2 = T`. -/
def AC (a T : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (a * (AC a T n).1 + T * (AC a T n).2, (AC a T n).1 + a * (AC a T n).2)

variable (a T : ℤ)

lemma AC_zero : AC a T 0 = (1, 0) := rfl

lemma AC_succ (n : ℕ) :
    AC a T (n + 1) = (a * (AC a T n).1 + T * (AC a T n).2, (AC a T n).1 + a * (AC a T n).2) := rfl

/-- The powers of a solution, coordinatewise. -/
lemma pow_xy {d : ℤ} (s : Solution₁ d) (n : ℕ) :
    (s ^ n).x = (AC s.x (d * s.y ^ 2) n).1 ∧ (s ^ n).y = s.y * (AC s.x (d * s.y ^ 2) n).2 := by
  induction n with
  | zero => simp [AC_zero, Solution₁.x_one, Solution₁.y_one]
  | succ n ih =>
    rw [pow_succ, Solution₁.x_mul, Solution₁.y_mul, ih.1, ih.2, AC_succ]
    constructor <;> ring

/-- `A n ≡ a ^ n` and `a * C n ≡ n * a ^ n` modulo `T`. -/
lemma AC_mod_T (n : ℕ) :
    T ∣ (AC a T n).1 - a ^ n ∧ T ∣ a * (AC a T n).2 - n * a ^ n := by
  induction n with
  | zero => simp [AC_zero]
  | succ n ih =>
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := ih
    rw [AC_succ]
    refine ⟨⟨a * k + (AC a T n).2, ?_⟩, ⟨a * k + a * l, ?_⟩⟩
    · have : (AC a T n).1 = a ^ n + T * k := by linarith
      rw [this]; ring
    · have h1 : (AC a T n).1 = a ^ n + T * k := by linarith
      have h2 : a * (AC a T n).2 = n * a ^ n + T * l := by linarith
      push_cast
      have : a * ((AC a T n).1 + a * (AC a T n).2) = a * (AC a T n).1 + a * (a * (AC a T n).2) := by
        ring
      rw [this, h2, h1]; ring

/-- The second-order expansion modulo `T ^ 2`. -/
lemma AC_mod_T2 (n : ℕ) :
    T ^ 2 ∣ a ^ 2 * (AC a T n).1 - (a ^ (n + 2) + (n.choose 2 : ℤ) * a ^ n * T) ∧
    T ^ 2 ∣ a ^ 3 * (AC a T n).2 - (n * a ^ (n + 2) + (n.choose 3 : ℤ) * a ^ n * T) := by
  induction n with
  | zero => simp [AC_zero]
  | succ n ih =>
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := ih
    obtain ⟨-, ⟨m, hm⟩⟩ := AC_mod_T a T n
    rw [AC_succ]
    have e2 : ((n + 1).choose 2 : ℤ) = n + n.choose 2 := by
      rw [Nat.choose_succ_succ]; push_cast; simp
    have e3 : ((n + 1).choose 3 : ℤ) = n.choose 2 + n.choose 3 := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    have hA : a ^ 2 * (AC a T n).1 = a ^ (n + 2) + (n.choose 2 : ℤ) * a ^ n * T + T ^ 2 * k := by
      linarith
    have hC : a ^ 3 * (AC a T n).2 = n * a ^ (n + 2) + (n.choose 3 : ℤ) * a ^ n * T + T ^ 2 * l := by
      linarith
    have hC1 : a * (AC a T n).2 = n * a ^ n + T * m := by linarith
    refine ⟨⟨a * k + a * m, ?_⟩, ⟨a * k + a * l, ?_⟩⟩
    · rw [e2]
      have : a ^ 2 * (a * (AC a T n).1 + T * (AC a T n).2)
          = a * (a ^ 2 * (AC a T n).1) + T * a * (a * (AC a T n).2) := by ring
      rw [this, hA, hC1]; push_cast; ring
    · rw [e3]
      have : a ^ 3 * ((AC a T n).1 + a * (AC a T n).2)
          = a * (a ^ 2 * (AC a T n).1) + a * (a ^ 3 * (AC a T n).2) := by ring
      rw [this, hA, hC]; push_cast; ring

/-- Lower bounds: `A n ≥ a ^ n` and `a * C n ≥ n * a ^ n` when `a ≥ 0`, `T ≥ 0`. -/
lemma AC_lower (ha : 0 ≤ a) (hT : 0 ≤ T) (n : ℕ) :
    a ^ n ≤ (AC a T n).1 ∧ (n : ℤ) * a ^ n ≤ a * (AC a T n).2 ∧ 0 ≤ (AC a T n).2 := by
  induction n with
  | zero => simp [AC_zero]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [AC_succ]
    have hpow : 0 ≤ a ^ n := pow_nonneg ha n
    refine ⟨?_, ?_, ?_⟩
    · have : 0 ≤ T * (AC a T n).2 := mul_nonneg hT h3
      calc a ^ (n + 1) = a * a ^ n := by ring
        _ ≤ a * (AC a T n).1 := mul_le_mul_of_nonneg_left h1 ha
        _ ≤ _ := by linarith
    · push_cast
      have : a * ((AC a T n).1 + a * (AC a T n).2) = a * (AC a T n).1 + a * (a * (AC a T n).2) := by
        ring
      rw [this]
      have e1 : a * a ^ n ≤ a * (AC a T n).1 := mul_le_mul_of_nonneg_left h1 ha
      have e2 : a * (n * a ^ n) ≤ a * (a * (AC a T n).2) := mul_le_mul_of_nonneg_left h2 ha
      calc ((n : ℤ) + 1) * a ^ (n + 1) = a * a ^ n + a * (n * a ^ n) := by ring
        _ ≤ _ := by linarith
    · have : 0 ≤ (AC a T n).1 := le_trans hpow h1
      have : 0 ≤ a * (AC a T n).2 := mul_nonneg ha h3
      linarith

/-- The `y`-coordinate of a solution divides that of its powers. -/
lemma y_dvd_pow_y {d : ℤ} (s : Solution₁ d) (n : ℕ) : s.y ∣ (s ^ n).y := by
  rw [(pow_xy s n).2]; exact dvd_mul_right _ _

/-- A prime dividing `d` does not divide the `x`-coordinate of a solution. -/
lemma not_dvd_x {d : ℤ} (s : Solution₁ d) {q : ℕ} (hq : q.Prime) (hqd : (q : ℤ) ∣ d)
    (hqx : (q : ℤ) ∣ s.x) : False := by
  have h := s.prop
  have h1 : (q : ℤ) ∣ s.x ^ 2 - d * s.y ^ 2 :=
    dvd_sub (dvd_pow hqx two_ne_zero) (dvd_mul_of_dvd_left hqd _)
  rw [h] at h1
  have := Int.eq_one_of_dvd_one (by positivity) h1
  exact hq.one_lt.ne' (by exact_mod_cast this)

/-- An integer greater than `1` has a prime factor. -/
lemma exists_prime_dvd {n : ℤ} (hn : 1 < n) : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ n := by
  have : n.natAbs ≠ 1 := by omega
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd this
  exact ⟨q, hq, Int.natCast_dvd.2 hqn⟩

/-- **Størmer's theorem.** A positive solution whose `y` has all its prime factors in `d` is the
fundamental solution. -/
theorem eq_fundamental {d : ℤ} {a₁ : Solution₁ d} (h : IsFundamental a₁) {s : Solution₁ d}
    (hx : 0 < s.x) (hy : 0 < s.y) (hdn : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ s.y → (q : ℤ) ∣ d) :
    s = a₁ := by
  obtain ⟨m, rfl⟩ := h.eq_pow_of_nonneg hx hy.le
  -- m ≠ 0
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [Solution₁.y_one] at hy
  by_cases hm1 : m = 1
  · subst hm1; simp
  exfalso
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨k, rfl⟩ := hpm
  set a := a₁.x with ha_def
  set b := a₁.y with hb_def
  set T := d * b ^ 2 with hT_def
  have ha1 : 1 < a := h.1
  have hb0 : 0 < b := h.2.1
  have hd0 : 0 < d := h.d_pos
  have hT0 : 0 ≤ T := by positivity
  have hTa : T = a ^ 2 - 1 := by have := a₁.prop; rw [hT_def]; linarith
  set c := (AC a T p).2 with hc_def
  -- every prime factor of `c` divides `d`
  have hcy : b * c ∣ (a₁ ^ (p * k)).y := by
    have e : (a₁ ^ p).y = b * c := (pow_xy a₁ p).2
    rw [← e, pow_mul]; exact y_dvd_pow_y _ k
  have hcd : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → (q : ℤ) ∣ d := fun q hq hqc =>
    hdn q hq (dvd_trans (dvd_trans hqc (dvd_mul_left c b)) hcy)
  -- every prime factor of `c` is `p`
  have hcp : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → q = p ∧ (p : ℤ) ∣ d := by
    intro q hq hqc
    have hqd := hcd q hq hqc
    have hqT : (q : ℤ) ∣ T := dvd_mul_of_dvd_left hqd _
    obtain ⟨-, hmod⟩ := AC_mod_T a T p
    rw [← hc_def] at hmod
    have h1 : (q : ℤ) ∣ (p : ℤ) * a ^ p := by
      have := dvd_sub (dvd_mul_of_dvd_right hqc a) (dvd_trans hqT hmod)
      have e : a * c - (a * c - (p : ℤ) * a ^ p) = (p : ℤ) * a ^ p := by ring
      rwa [e] at this
    rcases Int.Prime.dvd_mul' hq h1 with h2 | h2
    · have : q ∣ p := by exact_mod_cast h2
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 this
      subst hqp; exact ⟨rfl, hqd⟩
    · exact absurd (Int.Prime.dvd_pow' hq h2) (fun hqa => not_dvd_x a₁ hq hqd hqa)
  -- size of `c`
  obtain ⟨-, hlow, hc0⟩ := AC_lower a T (by linarith) hT0 p
  have hp2 := hp.two_le
  have hapow : a ^ 2 ≤ a ^ p := pow_le_pow_right₀ ha1.le hp2
  have hcbig : (p : ℤ) * a ≤ c := by
    -- a * c ≥ p * a ^ p ≥ p * a ^ 2
    have h1 : (p : ℤ) * a ^ 2 ≤ a * c := by
      calc (p : ℤ) * a ^ 2 ≤ p * a ^ p := by gcongr
        _ ≤ a * c := hlow
    nlinarith
  have hc1 : 1 < c := by
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp2
    nlinarith
  obtain ⟨q0, hq0, hq0c⟩ := exists_prime_dvd hc1
  obtain ⟨rfl, hpd⟩ := hcp q0 hq0 hq0c
  -- case analysis on `p`
  rcases (show q0 = 2 ∨ q0 = 3 ∨ 5 ≤ q0 by
      rcases hq0.eq_two_or_odd' with h2 | hodd
      · left; exact h2
      · have := hq0.two_le
        by_cases h3 : q0 = 3
        · right; left; exact h3
        · right; right
          rcases hodd with ⟨r, hr⟩
          omega) with h2 | h3 | h5
  · -- p = 2: c = 2a, and a prime factor of `a` would divide `d`
    subst h2
    have hc2 : c = 2 * a := by simp [hc_def, AC]; ring
    obtain ⟨q, hq, hqa⟩ := exists_prime_dvd ha1
    have := (hcp q hq (by rw [hc2]; exact dvd_mul_of_dvd_right hqa 2)).1
    subst this
    exact not_dvd_x a₁ hq hpd hqa
  · -- p = 3: c = 4a² - 1 = (2a - 1)(2a + 1), both factors would be powers of 3
    subst h3
    have hc3 : c = (2 * a - 1) * (2 * a + 1) := by
      simp [hc_def, AC]; rw [hTa]; ring
    obtain ⟨q, hq, hqa⟩ := exists_prime_dvd (show 1 < 2 * a - 1 by linarith)
    obtain ⟨q', hq', hqa'⟩ := exists_prime_dvd (show 1 < 2 * a + 1 by linarith)
    have e1 := (hcp q hq (by rw [hc3]; exact dvd_mul_of_dvd_left hqa _)).1
    have e2 := (hcp q' hq' (by rw [hc3]; exact dvd_mul_of_dvd_right hqa' _)).1
    subst e1; subst e2
    have : ((3 : ℕ) : ℤ) ∣ (2 * a + 1) - (2 * a - 1) := dvd_sub hqa' hqa
    have : (3 : ℤ) ∣ 2 := by simpa using this
    omega
  · -- p ≥ 5: c ≡ p a^(p-1) modulo p², so p² ∤ c, so c = p, too small
    obtain ⟨-, hmod2⟩ := AC_mod_T2 a T q0
    have hpT : ((q0 : ℤ)) ∣ T := dvd_mul_of_dvd_left hpd _
    have hch : (q0 : ℤ) ∣ (q0.choose 3 : ℤ) := by
      exact_mod_cast hq0.dvd_choose_self (by norm_num) (by omega)
    have hsq : (q0 : ℤ) ^ 2 ∣ T ^ 2 := pow_dvd_pow_of_dvd hpT 2
    have hmid : (q0 : ℤ) ^ 2 ∣ (q0.choose 3 : ℤ) * a ^ q0 * T := by
      have : (q0 : ℤ) ^ 2 = q0 * q0 := by ring
      rw [this]
      have : (q0.choose 3 : ℤ) * a ^ q0 * T = ((q0.choose 3 : ℤ) * a ^ q0) * T := rfl
      exact mul_dvd_mul (dvd_mul_of_dvd_left hch _) hpT
    have hkey : (q0 : ℤ) ^ 2 ∣ a ^ 3 * c - q0 * a ^ (q0 + 2) := by
      have := dvd_add (dvd_trans hsq hmod2) hmid
      have e : a ^ 3 * c - (q0 * a ^ (q0 + 2) + (q0.choose 3 : ℤ) * a ^ q0 * T)
          + (q0.choose 3 : ℤ) * a ^ q0 * T = a ^ 3 * c - q0 * a ^ (q0 + 2) := by ring
      rw [e] at this; exact this
    -- write c = p * c'
    obtain ⟨c', hc'⟩ := hq0c
    by_cases hc'1 : c' = 1
    · -- then c = p, contradicting c ≥ p * a
      rw [hc'1, mul_one] at hc'
      rw [hc'] at hcbig
      have : (0 : ℤ) < q0 := by exact_mod_cast hq0.pos
      nlinarith
    · have hc'pos : 0 < c' := by
        rcases lt_trichotomy c' 0 with h | h | h
        · have : c < 0 := by rw [hc']; exact mul_neg_of_pos_of_neg (by exact_mod_cast hq0.pos) h
          linarith
        · rw [h, mul_zero] at hc'; linarith
        · exact h
      obtain ⟨q, hq, hqc'⟩ := exists_prime_dvd (show 1 < c' by omega)
      have := (hcp q hq (by rw [hc']; exact dvd_mul_of_dvd_right hqc' _)).1
      subst this
      -- p² ∣ c, hence p² ∣ p * a^(p+2), hence p ∣ a
      have hc2 : (q : ℤ) ^ 2 ∣ c := by
        rw [hc', pow_two]; exact mul_dvd_mul_left _ hqc'
      have h1 : (q : ℤ) ^ 2 ∣ q * a ^ (q + 2) := by
        have := dvd_sub (dvd_mul_of_dvd_right hc2 (a ^ 3)) hkey
        simpa using this
      have h2 : (q : ℤ) ∣ a ^ (q + 2) := by
        rw [pow_two] at h1
        exact (mul_dvd_mul_iff_left (by exact_mod_cast hq.ne_zero)).1 h1
      exact not_dvd_x a₁ hq hpd (Int.Prime.dvd_pow' hq h2)

/-- Two positive solutions of `x² - d y² = 1` whose `y`-coordinates have all their prime
factors in `d` have the same `x`. -/
theorem pell_x_unique_of_dvd {d : ℤ} (hd0 : 0 < d) (hds : ¬ IsSquare d) {u a v b : ℤ}
    (hu : 0 < u) (ha : 0 < a) (hv : 0 < v) (hb : 0 < b)
    (hua : u ^ 2 - d * a ^ 2 = 1) (hvb : v ^ 2 - d * b ^ 2 = 1)
    (ha' : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ a → (q : ℤ) ∣ d)
    (hb' : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ b → (q : ℤ) ∣ d) : u = v := by
  obtain ⟨a₁, h⟩ := IsFundamental.exists_of_not_isSquare hd0 hds
  have e1 := eq_fundamental h (s := Solution₁.mk u a hua) (by simpa using hu) (by simpa using ha)
    (by simpa using ha')
  have e2 := eq_fundamental h (s := Solution₁.mk v b hvb) (by simpa using hv) (by simpa using hb)
    (by simpa using hb')
  have := congrArg Solution₁.x (e1.trans e2.symm)
  simpa using this

end Erdos850.Stormer
