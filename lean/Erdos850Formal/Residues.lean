import Erdos850Formal.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Soundness of the residue tests

For a match `x < y` and an offset `i`, the ratio `(y + i) / (x + i)` equals `∏ p ^ eₚ` over the
primes `p ∈ E x y i`, with signed exponents `eₚ = ex x y i p`. The sieve replaces each `eₚ` by its
digit `dig M x y i p = eₚ mod M ∈ [0, M)` and evaluates `s = ∏ p ^ digit`. This file proves that
the true digits pass every test of the sieve:

* `s_mul_X`: if every unit modulo `m` has order dividing `M` and the primes of `E x y i` are
  prime to `m`, then `s * (x + i) ≡ y + i (mod m)`;
* `s_pow_eq_one`: if a prime `q` divides `y - x` but not `x + i`, then `s ^ t ≡ 1 (mod q)` as soon
  as `q - 1 ∣ M * t`. This gives the test at a changing odd prime and the pinned-prime test;
* `s1_mod_four`: the test at `2`;
* `shared_cong`: the test modulo `p ^ 2`;
* `outside_ok`: the test at an outside prime;
* `pin_ok`: the pinned-prime test;
* `square_of_even_digits`: even digits give a square offset.
-/

namespace Erdos850

/-- Signed exponent change of `p` at offset `i`. -/
def ex (x y i p : ℕ) : ℤ := ((y + i).factorization p : ℤ) - ((x + i).factorization p : ℤ)

/-- The digit of `ex x y i p` modulo `M`. -/
def dig (M x y i p : ℕ) : ℕ := (ex x y i p % (M : ℤ)).toNat

/-- `∏ p ^ f p` over a list. -/
def lprod (bs : List ℕ) (f : ℕ → ℕ) : ℕ := (bs.map fun p => p ^ f p).prod

/-- Positive part of the ratio. -/
def numE (x y i : ℕ) (bs : List ℕ) : ℕ := lprod bs fun p => (ex x y i p).toNat

/-- Negative part of the ratio. -/
def denE (x y i : ℕ) (bs : List ℕ) : ℕ := lprod bs fun p => (-ex x y i p).toNat

/-- `bs` lists the primes whose exponent changes at offset `i`, each once. -/
def IsBase (x y i : ℕ) (bs : List ℕ) : Prop := bs.Nodup ∧ ∀ p, p ∈ bs ↔ p ∈ E x y i

variable {x y : ℕ}

lemma lprod_cons (p : ℕ) (bs : List ℕ) (f : ℕ → ℕ) :
    lprod (p :: bs) f = p ^ f p * lprod bs f := by simp [lprod]

lemma lprod_nil (f : ℕ → ℕ) : lprod [] f = 1 := by simp [lprod]

lemma lprod_ne_zero {bs : List ℕ} (hbs : ∀ p ∈ bs, p.Prime) (f : ℕ → ℕ) : lprod bs f ≠ 0 := by
  induction bs with
  | nil => simp [lprod_nil]
  | cons p bs ih =>
    rw [lprod_cons]
    exact Nat.mul_ne_zero (pow_ne_zero _ (hbs p (by simp)).ne_zero)
      (ih fun q hq => hbs q (by simp [hq]))

lemma lprod_coprime {bs : List ℕ} {m : ℕ} (hcop : ∀ p ∈ bs, Nat.Coprime p m) (f : ℕ → ℕ) :
    Nat.Coprime (lprod bs f) m := by
  induction bs with
  | nil => simp [lprod_nil]
  | cons p bs ih =>
    rw [lprod_cons]
    exact Nat.coprime_mul_iff_left.2 ⟨Nat.Coprime.pow_left _ (hcop p (by simp)),
      ih fun q hq => hcop q (by simp [hq])⟩

lemma factorization_lprod {bs : List ℕ} (hbs : ∀ p ∈ bs, p.Prime) (hnd : bs.Nodup)
    (f : ℕ → ℕ) (q : ℕ) : (lprod bs f).factorization q = if q ∈ bs then f q else 0 := by
  induction bs with
  | nil => simp [lprod_nil]
  | cons p bs ih =>
    have hp := hbs p (by simp)
    have hrest : ∀ r ∈ bs, r.Prime := fun r hr => hbs r (by simp [hr])
    have hpn : p ∉ bs := (List.nodup_cons.1 hnd).1
    rw [lprod_cons, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (lprod_ne_zero hrest f),
      Finsupp.add_apply, ih hrest (List.nodup_cons.1 hnd).2, Nat.factorization_pow,
      Finsupp.smul_apply, hp.factorization, smul_eq_mul, Finsupp.single_apply]
    by_cases hq : q = p
    · subst hq; simp [hpn]
    · have : p ≠ q := fun h => hq h.symm
      simp [this, hq]

lemma mem_base_prime {i : ℕ} {bs : List ℕ} (hb : IsBase x y i bs) {p : ℕ} (hp : p ∈ bs) :
    p.Prime := (prime_dvd_of_mem_E ((hb.2 p).1 hp)).1

lemma mem_base_dvd {i : ℕ} {bs : List ℕ} (hb : IsBase x y i bs) {p : ℕ} (hp : p ∈ bs) :
    p ∣ x + i := (prime_dvd_of_mem_E ((hb.2 p).1 hp)).2

/-- Exponents of an unchanged prime agree. -/
lemma factorization_eq_of_not_mem_E (h : IsMatch x y) {i q : ℕ} (hi : i < 3)
    (hq : q ∉ E x y i) : (x + i).factorization q = (y + i).factorization q := by
  rw [mem_E] at hq
  push_neg at hq
  by_cases hqx : q ∈ (x + i).primeFactors
  · exact hq hqx
  · have hqy : q ∉ (y + i).primeFactors := by rw [← h.2.2 i hi]; exact hqx
    have h1 : (x + i).factorization q = 0 := by
      by_contra hne
      exact hqx (Nat.support_factorization (x + i) ▸ Finsupp.mem_support_iff.2 hne)
    have h2 : (y + i).factorization q = 0 := by
      by_contra hne
      exact hqy (Nat.support_factorization (y + i) ▸ Finsupp.mem_support_iff.2 hne)
    rw [h1, h2]

/-- `(y + i) · den = (x + i) · num`: the ratio is `num / den`. -/
lemma y_mul_den (h : IsMatch x y) {i : ℕ} (hi : i < 3) {bs : List ℕ} (hb : IsBase x y i bs) :
    (y + i) * denE x y i bs = (x + i) * numE x y i bs := by
  have hx := h.1
  have hxy := h.2.1
  have hbs : ∀ p ∈ bs, p.Prime := fun p hp => mem_base_prime hb hp
  unfold denE numE
  apply Nat.eq_of_factorization_eq
  · exact Nat.mul_ne_zero (by omega) (lprod_ne_zero hbs _)
  · exact Nat.mul_ne_zero (by omega) (lprod_ne_zero hbs _)
  intro q
  rw [Nat.factorization_mul (by omega) (lprod_ne_zero hbs _),
    Nat.factorization_mul (by omega) (lprod_ne_zero hbs _), Finsupp.add_apply, Finsupp.add_apply,
    factorization_lprod hbs hb.1, factorization_lprod hbs hb.1]
  by_cases hq : q ∈ bs
  · simp only [hq, if_true, ex]
    omega
  · have := factorization_eq_of_not_mem_E h hi (fun hE => hq ((hb.2 q).2 hE))
    simp only [hq, if_false]
    omega

/-- The digit identity in a commutative group. -/
lemma digit_group {G : Type*} [CommGroup G] (u : G) {M t : ℕ} (hM : 0 < M) (hH : u ^ (M * t) = 1)
    (e : ℤ) : (u ^ (e % (M : ℤ)).toNat * u ^ (-e).toNat) ^ t = (u ^ e.toNat) ^ t := by
  have h1 : (((e % (M : ℤ)).toNat : ℕ) : ℤ) = e % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have h2 : (((-e).toNat : ℕ) : ℤ) - ((e.toNat : ℕ) : ℤ) = -e := by omega
  have h3 : e % (M : ℤ) = e - M * (e / M) := Int.emod_def e M
  set k := e / M
  have hexp : (((e % (M : ℤ)).toNat : ℕ) : ℤ) + (((-e).toNat : ℕ) : ℤ)
      = ((e.toNat : ℕ) : ℤ) + (M : ℤ) * (-k) := by
    rw [h1, h3]; linarith
  have : u ^ (e % (M : ℤ)).toNat * u ^ (-e).toNat = u ^ e.toNat * (u ^ M) ^ (-k) := by
    rw [← zpow_natCast u (e % (M : ℤ)).toNat, ← zpow_natCast u (-e).toNat, ← zpow_add, hexp,
      zpow_add, zpow_natCast, zpow_mul, zpow_natCast]
  rw [this, mul_pow]
  have : ((u ^ M) ^ (-k)) ^ t = 1 := by
    rw [← zpow_natCast ((u ^ M) ^ (-k)) t, ← zpow_mul, ← zpow_natCast u M, ← zpow_mul,
      show (M : ℤ) * (-k * t) = ((M * t : ℕ) : ℤ) * (-k) by push_cast; ring, zpow_mul,
      zpow_natCast, hH, one_zpow]
  rw [this, mul_one]

/-- The digit identity modulo `m`: `(s · den) ^ t ≡ num ^ t`. -/
lemma digit_congr {m M t : ℕ} (hM : 0 < M) (hH : ∀ u : (ZMod m)ˣ, u ^ (M * t) = 1)
    (f : ℕ → ℤ) {bs : List ℕ} (hcop : ∀ p ∈ bs, Nat.Coprime p m) :
    ((lprod bs fun p => (f p % (M : ℤ)).toNat : ℕ) : ZMod m) ^ t *
      ((lprod bs fun p => (-f p).toNat : ℕ) : ZMod m) ^ t =
      ((lprod bs fun p => (f p).toNat : ℕ) : ZMod m) ^ t := by
  induction bs with
  | nil => simp [lprod_nil]
  | cons p bs ih =>
    have hp := hcop p (by simp)
    have ih := ih fun q hq => hcop q (by simp [hq])
    simp only [lprod_cons, Nat.cast_mul, Nat.cast_pow]
    set u := ZMod.unitOfCoprime p hp
    have hu : (u : ZMod m) = (p : ZMod m) := ZMod.coe_unitOfCoprime p hp
    have key := congrArg (fun v : (ZMod m)ˣ => (v : ZMod m)) (digit_group u hM (hH u) (f p))
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, hu] at key
    calc ((p : ZMod m) ^ (f p % (M : ℤ)).toNat * ((lprod bs fun p => (f p % (M : ℤ)).toNat : ℕ) :
          ZMod m)) ^ t * ((p : ZMod m) ^ (-f p).toNat *
          ((lprod bs fun p => (-f p).toNat : ℕ) : ZMod m)) ^ t
        = ((p : ZMod m) ^ (f p % (M : ℤ)).toNat * (p : ZMod m) ^ (-f p).toNat) ^ t *
          (((lprod bs fun p => (f p % (M : ℤ)).toNat : ℕ) : ZMod m) ^ t *
          ((lprod bs fun p => (-f p).toNat : ℕ) : ZMod m) ^ t) := by ring
      _ = _ := by rw [key, ih]; ring

/-- If every unit modulo `m` has order dividing `M` and the primes at offset `i` are prime to `m`,
then `s * (x + i) ≡ y + i (mod m)`. -/
lemma s_mul_X (h : IsMatch x y) {i : ℕ} (hi : i < 3) {bs : List ℕ} (hb : IsBase x y i bs)
    {m M : ℕ} (hM : 0 < M) (hH : ∀ u : (ZMod m)ˣ, u ^ M = 1) (hcop : ∀ p ∈ bs, Nat.Coprime p m) :
    ((lprod bs (dig M x y i) : ℕ) : ZMod m) * ((x + i : ℕ) : ZMod m) = ((y + i : ℕ) : ZMod m) := by
  have hc := digit_congr (t := 1) hM (fun u => by simpa using hH u) (ex x y i) hcop
  simp only [pow_one] at hc
  have hR := congrArg (fun n : ℕ => (n : ZMod m)) (y_mul_den h hi hb)
  simp only [Nat.cast_mul, denE, numE] at hR
  have hu : IsUnit ((lprod bs fun p => (-ex x y i p).toNat : ℕ) : ZMod m) :=
    (ZMod.unitOfCoprime _ (lprod_coprime hcop _)).isUnit
  apply hu.mul_right_cancel
  rw [show dig M x y i = fun p => (ex x y i p % (M : ℤ)).toNat from rfl]
  calc ((lprod bs fun p => (ex x y i p % (M : ℤ)).toNat : ℕ) : ZMod m) * ((x + i : ℕ) : ZMod m) *
        ((lprod bs fun p => (-ex x y i p).toNat : ℕ) : ZMod m)
      = ((lprod bs fun p => (ex x y i p % (M : ℤ)).toNat : ℕ) : ZMod m) *
        ((lprod bs fun p => (-ex x y i p).toNat : ℕ) : ZMod m) * ((x + i : ℕ) : ZMod m) := by ring
    _ = ((lprod bs fun p => (ex x y i p).toNat : ℕ) : ZMod m) * ((x + i : ℕ) : ZMod m) := by
        rw [hc]
    _ = _ := by rw [mul_comm, ← hR]

/-- Units modulo a prime `q` have order dividing `q - 1`. -/
lemma units_pow_of_dvd {q n : ℕ} (hq : q.Prime) (hn : q - 1 ∣ n) (u : (ZMod q)ˣ) : u ^ n = 1 := by
  have := Fact.mk hq
  obtain ⟨k, rfl⟩ := hn
  rw [pow_mul, ZMod.units_pow_card_sub_one_eq_one, one_pow]

/-- If a prime `q` divides `y - x` but not `x + i`, then `s ^ t ≡ 1 (mod q)` once `q - 1 ∣ M t`. -/
lemma s_pow_eq_one (h : IsMatch x y) {i : ℕ} (hi : i < 3) {bs : List ℕ} (hb : IsBase x y i bs)
    {q M t : ℕ} (hq : q.Prime) (hqX : ¬ q ∣ x + i) (hqD : q ∣ y - x) (hM : 0 < M)
    (hdiv : q - 1 ∣ M * t) : ((lprod bs (dig M x y i) : ℕ) : ZMod q) ^ t = 1 := by
  have := Fact.mk hq
  have hcop : ∀ p ∈ bs, Nat.Coprime p q := by
    intro p hp
    have hpp := mem_base_prime hb hp
    rw [Nat.coprime_primes hpp hq]
    rintro rfl
    exact hqX (mem_base_dvd hb hp)
  have hc := digit_congr hM (units_pow_of_dvd hq hdiv) (ex x y i) hcop
  have hR := congrArg (fun n : ℕ => (n : ZMod q)) (y_mul_den h hi hb)
  simp only [Nat.cast_mul] at hR
  -- `y + i ≡ x + i (mod q)` and `x + i` is a unit
  have hxy : ((y + i : ℕ) : ZMod q) = ((x + i : ℕ) : ZMod q) := by
    have e : y + i = (x + i) + (y - x) := by have := h.2.1; omega
    rw [e, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 hqD, add_zero]
  have hX : ((x + i : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqX
  rw [hxy] at hR
  have hnd : ((numE x y i bs : ℕ) : ZMod q) = ((denE x y i bs : ℕ) : ZMod q) :=
    (mul_left_cancel₀ hX hR).symm
  have hden : ((denE x y i bs : ℕ) : ZMod q) ≠ 0 := by
    have := (ZMod.unitOfCoprime _ (lprod_coprime hcop (fun p => (-ex x y i p).toNat))).ne_zero
    simpa [denE] using this
  rw [show dig M x y i = fun p => (ex x y i p % (M : ℤ)).toNat from rfl]
  have hc' : ((lprod bs fun p => (ex x y i p % (M : ℤ)).toNat : ℕ) : ZMod q) ^ t *
      ((denE x y i bs : ℕ) : ZMod q) ^ t = ((denE x y i bs : ℕ) : ZMod q) ^ t := by
    have hc2 : ((lprod bs fun p => (ex x y i p % (M : ℤ)).toNat : ℕ) : ZMod q) ^ t *
        ((denE x y i bs : ℕ) : ZMod q) ^ t = ((numE x y i bs : ℕ) : ZMod q) ^ t := hc
    rw [hnd] at hc2; exact hc2
  have hpow : ((denE x y i bs : ℕ) : ZMod q) ^ t ≠ 0 := pow_ne_zero _ hden
  calc _ = ((lprod bs fun p => (ex x y i p % (M : ℤ)).toNat : ℕ) : ZMod q) ^ t *
        ((denE x y i bs : ℕ) : ZMod q) ^ t / ((denE x y i bs : ℕ) : ZMod q) ^ t := by
          field_simp
    _ = 1 := by rw [hc', div_self hpow]

/-- `q - 1 ∣ M · ((q - 1) / gcd (q - 1) M)`. -/
lemma dvd_mul_div_gcd (q M : ℕ) : q - 1 ∣ M * ((q - 1) / Nat.gcd (q - 1) M) := by
  have h1 : Nat.gcd (q - 1) M ∣ M := Nat.gcd_dvd_right _ _
  have h2 : Nat.gcd (q - 1) M ∣ q - 1 := Nat.gcd_dvd_left _ _
  have := Nat.mul_dvd_mul_right h1 ((q - 1) / Nat.gcd (q - 1) M)
  rwa [Nat.mul_div_cancel' h2] at this

/-- **Test at a changing odd prime.** -/
theorem changing_ok (h : IsMatch x y) {i j p : ℕ} (hi : i < 3) (hj : j < 3) (hij : i ≠ j)
    (hp : p ∈ E x y i) (hodd : p ≠ 2) {bs : List ℕ} (hb : IsBase x y j bs) {M : ℕ} (hM : 0 < M) :
    ((lprod bs (dig M x y j) : ℕ) : ZMod p) ^ ((p - 1) / Nat.gcd (p - 1) M) = 1 :=
  s_pow_eq_one h hj hb (prime_dvd_of_mem_E hp).1 (ratio_one_mod_changing h hi hj hij hp hodd).1
    (dvd_gap h hi (mem_E.1 hp).1) hM (dvd_mul_div_gcd p M)

/-- Units modulo `n` have order dividing `M` when `φ(n) ∣ M`. -/
lemma units_pow_of_totient_dvd {n M : ℕ} (hn : 0 < n) (hM : Nat.totient n ∣ M) (u : (ZMod n)ˣ) :
    u ^ M = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨k, rfl⟩ := hM
  rw [pow_mul, ZMod.pow_totient, one_pow]

/-- The test modulo `p ^ 2`: if `p ∈ E x y i` is odd and `p (p - 1) ∣ M`, then for the other two
offsets `j, k`, `(j - i)(sⱼ - 1) ≡ (k - i)(sₖ - 1) (mod p²)`. -/
theorem shared_cong (h : IsMatch x y) {i j k p : ℕ} (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hij : i ≠ j) (hik : i ≠ k) (hp : p ∈ E x y i) (hodd : p ≠ 2)
    {bj bk : List ℕ} (hbj : IsBase x y j bj) (hbk : IsBase x y k bk) {M : ℕ} (hM : 0 < M)
    (hpM : p * (p - 1) ∣ M) :
    ((p : ℤ) ^ 2) ∣ ((j : ℤ) - i) * ((lprod bj (dig M x y j) : ℕ) - 1) -
      ((k : ℤ) - i) * ((lprod bk (dig M x y k) : ℕ) - 1) := by
  obtain ⟨hpp, hpX⟩ := prime_dvd_of_mem_E hp
  have hD : p ∣ y - x := dvd_gap h hi (mem_E.1 hp).1
  have hxy := h.2.1
  -- each other offset: `p² ∣ (s - 1)(x + l) - D` and `p ∣ s - 1`
  have one : ∀ l (bl : List ℕ), l < 3 → i ≠ l → IsBase x y l bl →
      ((p : ℤ) ^ 2) ∣ ((l : ℤ) - i) * ((lprod bl (dig M x y l) : ℕ) - 1) - ((y : ℤ) - x) := by
    intro l bl hl hil hbl
    have hnot := (ratio_one_mod_changing h hi hl hil hp hodd).1
    have hcop : ∀ r ∈ bl, Nat.Coprime r (p ^ 2) := by
      intro r hr
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_primes (mem_base_prime hbl hr) hpp]
      rintro rfl; exact hnot (mem_base_dvd hbl hr)
    have htot : Nat.totient (p ^ 2) ∣ M := by
      rw [Nat.totient_prime_pow hpp (by norm_num)]; simpa [mul_comm] using hpM
    have h2 := s_mul_X h hl hbl hM (units_pow_of_totient_dvd (pow_pos hpp.pos 2) htot) hcop
    have h2' : (((lprod bl (dig M x y l) : ℕ) : ℤ) : ZMod ((p ^ 2 : ℕ))) * (((x + l : ℕ) : ℤ)) =
        (((y + l : ℕ) : ℤ) : ZMod (p ^ 2)) := by exact_mod_cast h2
    rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub] at h2'
    -- `p ∣ s - 1`
    have h1 := s_pow_eq_one h hl hbl (t := 1) hpp hnot hD hM (by
      rw [mul_one]; exact dvd_trans (Dvd.intro_left p rfl) hpM)
    rw [pow_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.2 hpp.one_lt.ne']
      at h1
    have hps : (p : ℤ) ∣ ((lprod bl (dig M x y l) : ℕ) : ℤ) - 1 := by
      have := Nat.mod_add_div (lprod bl (dig M x y l)) p
      rw [h1] at this
      exact ⟨((lprod bl (dig M x y l)) / p : ℕ), by push_cast; linarith [this]⟩
    obtain ⟨a, ha⟩ := hps
    obtain ⟨b, hb⟩ := (Int.natCast_dvd_natCast.2 hpX : (p : ℤ) ∣ ((x + i : ℕ) : ℤ))
    obtain ⟨c, hc⟩ := h2'
    push_cast at hb hc ⊢
    refine ⟨-c - a * b, ?_⟩
    have e : ((l : ℤ) - i) = ((x : ℤ) + l) - ((x : ℤ) + i) := by ring
    rw [e]
    nlinarith [hc, ha, hb]
  have h1 := one j bj hj hij hbj
  have h2 := one k bk hk hik hbk
  have := dvd_sub h1 h2
  have e : ((j : ℤ) - i) * ((lprod bj (dig M x y j) : ℕ) - 1) - ((y : ℤ) - x) -
      (((k : ℤ) - i) * ((lprod bk (dig M x y k) : ℕ) - 1) - ((y : ℤ) - x)) =
      ((j : ℤ) - i) * ((lprod bj (dig M x y j) : ℕ) - 1) -
      ((k : ℤ) - i) * ((lprod bk (dig M x y k) : ℕ) - 1) := by ring
  rwa [e] at this

/-- The progression identity and distinctness in a field, from `sⱼ (X + j) = Y + j`. -/
lemma field_identity {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {X Y s0 s1 s2 : F}
    (e0 : s0 * X = Y) (e1 : s1 * (X + 1) = Y + 1) (e2 : s2 * (X + 2) = Y + 2)
    (z0 : X = 0 → Y = 0) (z1 : X + 1 = 0 → Y + 1 = 0) (z2 : X + 2 = 0 → Y + 2 = 0) :
    2 * s0 * s2 - s0 * s1 - s1 * s2 - s0 - s2 + 2 * s1 = 0 ∧
    (s0 = s1 → s0 = 1) ∧ (s0 = s2 → s0 = 1) ∧ (s1 = s2 → s1 = 1) := by
  set D := Y - X
  have t0 : (s0 - 1) * X = D := by simp only [D]; linear_combination e0
  have t1 : (s1 - 1) * (X + 1) = D := by simp only [D]; linear_combination e1
  have t2 : (s2 - 1) * (X + 2) = D := by simp only [D]; linear_combination e2
  have hid : (2 * s0 * s2 - s0 * s1 - s1 * s2 - s0 - s2 + 2 * s1) * (X * (X + 1) * (X + 2)) = 0 := by
    linear_combination ((X + 1) * (X + 2) * (2 * (s2 - 1) - (s1 - 1))) * t0
      + (-(X + 2) * (D + X * (s2 - 1))) * t1 + (D * (2 * (X + 1) - X)) * t2
  by_cases hX : X * (X + 1) * (X + 2) = 0
  · -- one of `X, X + 1, X + 2` vanishes; then `D = 0` and the other two ratios are `1`
    have hD : D = 0 := by
      rcases mul_eq_zero.1 hX with hX' | hX'
      · rcases mul_eq_zero.1 hX' with h0 | h0
        · simp only [D]; rw [z0 h0, h0]; ring
        · have := z1 h0; simp only [D]; linear_combination this - h0
      · have := z2 hX'; simp only [D]; linear_combination this - hX'
    rw [hD] at t0 t1 t2
    have n01 : ¬ (X = 0 ∧ X + 1 = 0) := fun ⟨a, b⟩ => by
      have : (1 : F) = 0 := by linear_combination b - a
      exact one_ne_zero this
    have n02 : ¬ (X = 0 ∧ X + 2 = 0) := fun ⟨a, b⟩ => h2 (by linear_combination b - a)
    have n12 : ¬ (X + 1 = 0 ∧ X + 2 = 0) := fun ⟨a, b⟩ => by
      have : (1 : F) = 0 := by linear_combination b - a
      exact one_ne_zero this
    have r0 : X ≠ 0 → s0 = 1 := fun hn => by
      have := (mul_eq_zero.1 t0).resolve_right hn; linear_combination this
    have r1 : X + 1 ≠ 0 → s1 = 1 := fun hn => by
      have := (mul_eq_zero.1 t1).resolve_right hn; linear_combination this
    have r2 : X + 2 ≠ 0 → s2 = 1 := fun hn => by
      have := (mul_eq_zero.1 t2).resolve_right hn; linear_combination this
    by_cases a0 : X = 0
    · have b1 := r1 (fun hh => n01 ⟨a0, hh⟩); have b2 := r2 (fun hh => n02 ⟨a0, hh⟩)
      subst b1; subst b2
      refine ⟨by ring, fun e => by rw [e], fun e => by rw [e], fun _ => rfl⟩
    by_cases a1 : X + 1 = 0
    · have b0 := r0 a0; have b2 := r2 (fun hh => n12 ⟨a1, hh⟩)
      subst b0; subst b2
      exact ⟨by ring, fun _ => rfl, fun _ => rfl, fun e => by rw [e]⟩
    · have b0 := r0 a0; have b1 := r1 a1
      subst b0; subst b1
      exact ⟨by ring, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨(mul_eq_zero.1 hid).resolve_right hX, ?_, ?_, ?_⟩
    · have hX0 : X ≠ 0 := fun hh => hX (by rw [hh]; ring)
      have hX1 : X + 1 ≠ 0 := fun hh => hX (by rw [hh]; ring)
      intro e
      rw [← e] at t1
      have : D = 0 := by
        have hh : (s0 - 1) * ((X + 1) - X) = 0 := by linear_combination t1 - t0
        have : s0 - 1 = 0 := by simpa using hh
        rw [← t0, this, zero_mul]
      rw [this] at t0
      have := (mul_eq_zero.1 t0).resolve_right hX0; linear_combination this
    · have hX0 : X ≠ 0 := fun hh => hX (by rw [hh]; ring)
      intro e
      rw [← e] at t2
      have hh : (s0 - 1) * 2 = 0 := by linear_combination t2 - t0
      have : s0 - 1 = 0 := (mul_eq_zero.1 hh).resolve_right h2
      linear_combination this
    · have hX1 : X + 1 ≠ 0 := fun hh => hX (by rw [hh]; ring)
      intro e
      rw [← e] at t2
      have hh : (s1 - 1) * 1 = 0 := by linear_combination t2 - t1
      have : s1 - 1 = 0 := by simpa using hh
      linear_combination this

/-- **Test at an outside prime.** If `ℓ` is an odd prime outside `S x y` and `ℓ - 1 ∣ M`, the three
residues satisfy the progression identity and no two are equal unless both are `1`. -/
theorem outside_ok (h : IsMatch x y) {l M : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hlS : l ∉ S x y)
    (hM : 0 < M) (hlM : l - 1 ∣ M) {b0 b1 b2 : List ℕ} (hb0 : IsBase x y 0 b0)
    (hb1 : IsBase x y 1 b1) (hb2 : IsBase x y 2 b2) :
    let s0 : ZMod l := (lprod b0 (dig M x y 0) : ℕ)
    let s1 : ZMod l := (lprod b1 (dig M x y 1) : ℕ)
    let s2 : ZMod l := (lprod b2 (dig M x y 2) : ℕ)
    2 * s0 * s2 - s0 * s1 - s1 * s2 - s0 - s2 + 2 * s1 = 0 ∧
    (s0 = s1 → s0 = 1) ∧ (s0 = s2 → s0 = 1) ∧ (s1 = s2 → s1 = 1) := by
  intro s0 s1 s2
  have := Fact.mk hl
  have hcop : ∀ (i : ℕ) (bs : List ℕ), IsBase x y i bs → i < 3 → ∀ p ∈ bs, Nat.Coprime p l := by
    intro i bs hb hi p hp
    rw [Nat.coprime_primes (mem_base_prime hb hp) hl]
    rintro rfl
    apply hlS
    have := (hb.2 p).1 hp
    simp only [S, Finset.mem_union]
    interval_cases i <;> simp_all
  have e : ∀ (i : ℕ) (bs : List ℕ), IsBase x y i bs → i < 3 →
      ((lprod bs (dig M x y i) : ℕ) : ZMod l) * ((x + i : ℕ) : ZMod l) = ((y + i : ℕ) : ZMod l) :=
    fun i bs hb hi => s_mul_X h hi hb hM (units_pow_of_dvd hl hlM) (hcop i bs hb hi)
  have z : ∀ i : ℕ, i < 3 → ((x + i : ℕ) : ZMod l) = 0 → ((y + i : ℕ) : ZMod l) = 0 := by
    intro i hi hz
    rw [ZMod.natCast_eq_zero_iff] at hz ⊢
    have hx := h.1
    have hmem : l ∈ (x + i).primeFactors := Nat.mem_primeFactors.2 ⟨hl, hz, by omega⟩
    rw [h.2.2 i hi] at hmem
    exact Nat.dvd_of_mem_primeFactors hmem
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 this)
  have e0 := e 0 b0 hb0 (by norm_num)
  have e1 := e 1 b1 hb1 (by norm_num)
  have e2 := e 2 b2 hb2 (by norm_num)
  have z0 := z 0 (by norm_num)
  have z1 := z 1 (by norm_num)
  have z2 := z 2 (by norm_num)
  push_cast at e0 e1 e2 z0 z1 z2
  simp only [add_zero] at e0 z0
  exact field_identity h2 e0 e1 e2 z0 z1 z2

/-- Valuation of `2` and residues modulo `4`. -/
lemma mod_four_of_fact {n : ℕ} (hn : n ≠ 0) (h1 : n.factorization 2 = 1) : n % 4 = 2 := by
  have h2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn).2 (by omega)
  have h4 : ¬ 2 ^ 2 ∣ n := fun hd => by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn).1 hd; omega
  have : ¬ 4 ∣ n := by simpa using h4
  omega

lemma mod_four_of_fact' {n : ℕ} (hn : n ≠ 0) (h2 : 2 ≤ n.factorization 2) : n % 4 = 0 := by
  have := (Nat.prime_two.pow_dvd_iff_le_factorization hn).2 h2
  have : 4 ∣ n := by simpa using this
  omega

/-- **Test at `2`.** If `2 ∈ S x y` but `2 ∉ E x y 1`, then `s₁ ≡ 3 (mod 4)` when `2` changes at
both endpoints and `s₁ ≡ 1 (mod 4)` otherwise. -/
theorem s1_mod_four (h : IsMatch x y) (h2S : 2 ∈ S x y) (h21 : 2 ∉ E x y 1) {b1 : List ℕ}
    (hb1 : IsBase x y 1 b1) {M : ℕ} (hM : 0 < M) (hMe : 2 ∣ M) :
    ((lprod b1 (dig M x y 1) : ℕ) : ZMod 4) =
      if 2 ∈ E x y 0 ∧ 2 ∈ E x y 2 then 3 else 1 := by
  have hx := h.1
  have hxy := h.2.1
  have hcop : ∀ p ∈ b1, Nat.Coprime p 4 := by
    intro p hp
    have hpp := mem_base_prime hb1 hp
    have : p ≠ 2 := fun e => h21 (e ▸ (hb1.2 p).1 hp)
    have : Nat.Coprime p 2 := (Nat.coprime_primes hpp Nat.prime_two).2 this
    simpa using Nat.Coprime.pow_right 2 this
  have htot : Nat.totient 4 ∣ M := by
    have : Nat.totient 4 = 2 := by decide
    rw [this]; exact hMe
  have e1 := s_mul_X h (by norm_num) hb1 hM (units_pow_of_totient_dvd (by norm_num) htot) hcop
  -- `2` divides `x` or `x + 2`, so `x + 1` is odd
  have h2E : 2 ∈ E x y 0 ∨ 2 ∈ E x y 2 := by
    simp only [S, Finset.mem_union] at h2S; tauto
  have hX1 : (x + 1) % 2 = 1 := by
    rcases h2E with hE | hE
    · have := (prime_dvd_of_mem_E hE).2; omega
    · have := (prime_dvd_of_mem_E hE).2; omega
  -- residue of `y - x` modulo 4
  have hy0 : y ≠ 0 := by omega
  have hD : (if 2 ∈ E x y 0 ∧ 2 ∈ E x y 2 then (y - x) % 4 = 2 else (y - x) % 4 = 0) := by
    have m0 : ∀ i, i < 3 → 2 ∈ E x y i →
        (x + i).factorization 2 ≠ (y + i).factorization 2 ∧ 2 ∣ x + i ∧ 2 ∣ y + i := by
      intro i hi hE
      obtain ⟨-, hd⟩ := prime_dvd_of_mem_E hE
      refine ⟨(mem_E.1 hE).2, hd, ?_⟩
      have hm : 2 ∈ (x + i).primeFactors := (mem_E.1 hE).1
      rw [h.2.2 i hi] at hm
      exact Nat.dvd_of_mem_primeFactors hm
    split_ifs with hb
    · obtain ⟨hE0, hE2⟩ := hb
      obtain ⟨n0, d0, d0'⟩ := m0 0 (by norm_num) hE0
      obtain ⟨n2, d2, d2'⟩ := m0 2 (by norm_num) hE2
      simp only [add_zero] at n0 d0 d0'
      have vx0 : 1 ≤ x.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 d0
      have vy0 : 1 ≤ y.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 d0'
      have vx2 : 1 ≤ (x + 2).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 d2
      have vy2 : 1 ≤ (y + 2).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 d2'
      rcases two_adic_one x d0 (by omega) with hx1 | hx1
      · have a := mod_four_of_fact (by omega) hx1
        have b := mod_four_of_fact' (by omega) (show 2 ≤ y.factorization 2 by omega)
        omega
      · have a := mod_four_of_fact (by omega) hx1
        have b := mod_four_of_fact' (by omega) (show 2 ≤ (y + 2).factorization 2 by omega)
        omega
    · -- exactly one endpoint
      have one : ∀ i k, (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) → 2 ∈ E x y i → 2 ∉ E x y k →
          (y - x) % 4 = 0 := by
        rintro i k hik hEi hEk
        have hk3 : k < 3 := by omega
        have hi3 : i < 3 := by omega
        obtain ⟨ni, di, di'⟩ := m0 i hi3 hEi
        have ek := factorization_eq_of_not_mem_E h hk3 hEk
        have dk : 2 ∣ x + k := by rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have dk' : 2 ∣ y + k := by rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have vk : 1 ≤ (x + k).factorization 2 :=
          (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 dk
        by_cases hk1 : (x + k).factorization 2 = 1
        · have a := mod_four_of_fact (by omega) hk1
          have b := mod_four_of_fact (by omega) (show (y + k).factorization 2 = 1 by omega)
          omega
        · -- then the other endpoint has valuation 1 on both sides, contradicting `2 ∈ E x y i`
          have hxi : (x + i).factorization 2 = 1 := by
            rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases two_adic_one x (by simpa using di) (by omega) with h' | h'
              · simpa using h'
              · omega
            · rcases two_adic_one x (by omega) (by omega) with h' | h'
              · simp only [add_zero] at hk1; omega
              · exact h'
          have hyi : (y + i).factorization 2 = 1 := by
            rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases two_adic_one y (by simpa using di') (by omega) with h' | h'
              · simpa using h'
              · omega
            · rcases two_adic_one y (by omega) (by omega) with h' | h'
              · simp only [add_zero] at hk1 ek; omega
              · exact h'
          exact absurd (hxi.trans hyi.symm) ni
      rcases h2E with hE | hE
      · exact one 0 2 (Or.inl ⟨rfl, rfl⟩) hE (fun h' => hb ⟨hE, h'⟩)
      · exact one 2 0 (Or.inr ⟨rfl, rfl⟩) hE (fun h' => hb ⟨h', hE⟩)
  -- conclude in `ZMod 4`
  have hy1 : ((y + 1 : ℕ) : ZMod 4) = ((x + 1 : ℕ) : ZMod 4) + ((y - x : ℕ) : ZMod 4) := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [hy1] at e1
  have hXv : ((x + 1 : ℕ) : ZMod 4) = 1 ∨ ((x + 1 : ℕ) : ZMod 4) = 3 := by
    have : (x + 1) % 4 = 1 ∨ (x + 1) % 4 = 3 := by omega
    rcases this with h' | h'
    · left; rw [← ZMod.natCast_mod, h']; rfl
    · right; rw [← ZMod.natCast_mod, h']; rfl
  generalize ((lprod b1 (dig M x y 1) : ℕ) : ZMod 4) = s at e1 ⊢
  split_ifs at hD ⊢ with hb
  · have hDv : ((y - x : ℕ) : ZMod 4) = 2 := by rw [← ZMod.natCast_mod, hD]; rfl
    rw [hDv] at e1
    generalize ((x + 1 : ℕ) : ZMod 4) = X at e1 hXv
    revert s X; decide
  · have hDv : ((y - x : ℕ) : ZMod 4) = 0 := by rw [← ZMod.natCast_mod, hD]; rfl
    rw [hDv] at e1
    generalize ((x + 1 : ℕ) : ZMod 4) = X at e1 hXv
    revert s X; decide

/-- If a prime `q` divides `y - x` but not `x + i`, then `num ≡ den (mod q)`. -/
lemma num_eq_den (h : IsMatch x y) {i : ℕ} (hi : i < 3) {bs : List ℕ} (hb : IsBase x y i bs)
    {q : ℕ} (hq : q.Prime) (hqX : ¬ q ∣ x + i) (hqD : q ∣ y - x) :
    ((numE x y i bs : ℕ) : ZMod q) = ((denE x y i bs : ℕ) : ZMod q) := by
  have := Fact.mk hq
  have hR := congrArg (fun n : ℕ => (n : ZMod q)) (y_mul_den h hi hb)
  simp only [Nat.cast_mul] at hR
  have hxy : ((y + i : ℕ) : ZMod q) = ((x + i : ℕ) : ZMod q) := by
    have e : y + i = (x + i) + (y - x) := by have := h.2.1; omega
    rw [e, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 hqD, add_zero]
  have hX : ((x + i : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqX
  rw [hxy] at hR
  exact (mul_left_cancel₀ hX hR).symm

/-- Conversely, `num ≡ den (mod l)` with `den` prime to `l` gives `l ∣ y - x`. -/
lemma dvd_gap_of_num_eq_den (h : IsMatch x y) {i : ℕ} (hi : i < 3) {bs : List ℕ}
    (hb : IsBase x y i bs) {l : ℕ} (hl : l.Prime) (hcop : ∀ p ∈ bs, Nat.Coprime p l)
    (hnd : ((numE x y i bs : ℕ) : ZMod l) = ((denE x y i bs : ℕ) : ZMod l)) : l ∣ y - x := by
  have := Fact.mk hl
  have hR := congrArg (fun n : ℕ => (n : ZMod l)) (y_mul_den h hi hb)
  simp only [Nat.cast_mul] at hR
  rw [hnd] at hR
  have hu : IsUnit ((denE x y i bs : ℕ) : ZMod l) :=
    (ZMod.unitOfCoprime _ (lprod_coprime hcop _)).isUnit
  have e := hu.mul_right_cancel (a := ((y + i : ℕ) : ZMod l)) (c := ((x + i : ℕ) : ZMod l)) hR
  have e2 : y + i = (x + i) + (y - x) := by have := h.2.1; omega
  rw [e2, Nat.cast_add] at e
  have : ((y - x : ℕ) : ZMod l) = 0 := by
    have := congrArg (· - ((x + i : ℕ) : ZMod l)) e
    simpa using this
  exact (ZMod.natCast_eq_zero_iff _ _).1 this

/-- For a pure offset `E x y j = {p}`, the order of `p` modulo any prime `q ∈ S x y` other than
`p` and `2` divides the exponent of `p`. -/
lemma orderOf_dvd_ex (h : IsMatch x y) {j p q : ℕ} (hj : j < 3) (hEj : ∀ r, r ∈ E x y j ↔ r = p)
    (hqS : q ∈ S x y) (hq2 : q ≠ 2) (hqp : q ≠ p) :
    (orderOf (p : ZMod q) : ℤ) ∣ ex x y j p := by
  -- `q` changes at another offset `i`
  obtain ⟨i, hi, hij, hqE⟩ : ∃ i, i < 3 ∧ i ≠ j ∧ q ∈ E x y i := by
    simp only [S, Finset.mem_union] at hqS
    have hqj : q ∉ E x y j := fun h' => hqp ((hEj q).1 h')
    rcases hqS with (h0 | h1) | h2
    · exact ⟨0, by norm_num, fun e => hqj (e ▸ h0), h0⟩
    · exact ⟨1, by norm_num, fun e => hqj (e ▸ h1), h1⟩
    · exact ⟨2, by norm_num, fun e => hqj (e ▸ h2), h2⟩
  obtain ⟨hqp', hqX⟩ := prime_dvd_of_mem_E hqE
  have := Fact.mk hqp'
  have hpE : p ∈ E x y j := (hEj p).2 rfl
  have hpp := (prime_dvd_of_mem_E hpE).1
  have hb : IsBase x y j [p] := ⟨List.nodup_singleton p, fun r => by simp [hEj r]⟩
  have hnd := num_eq_den h hj hb hqp' (ratio_one_mod_changing h hi hj hij hqE hq2).1
    (dvd_gap h hi (mem_E.1 hqE).1)
  simp only [numE, denE, lprod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Nat.cast_pow] at hnd
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp').2 (fun e => hqp e.symm)
  set u := ZMod.unitOfCoprime p hcop
  have hu : (u : ZMod q) = (p : ZMod q) := ZMod.coe_unitOfCoprime p hcop
  have hu1 : u ^ (ex x y j p) = 1 := by
    have e1 : u ^ (ex x y j p).toNat = u ^ (-ex x y j p).toNat := by
      apply Units.ext; simp only [Units.val_pow_eq_pow_val, hu]; exact hnd
    have : ex x y j p = ((ex x y j p).toNat : ℤ) - ((-ex x y j p).toNat : ℤ) := by omega
    rw [this, zpow_sub, zpow_natCast, zpow_natCast, e1, mul_inv_cancel]
  rw [← hu, orderOf_units]
  exact orderOf_dvd_iff_zpow_eq_one.2 hu1

/-- **Pinned-prime test.** Let offset `j` carry the single prime `p`, let `L` divide every integer
that all the orders of `p` modulo the odd primes of `S x y \ {p}` divide, and let `l` be an odd prime
outside `S x y` with `p ^ L ≡ 1 (mod l)`. Then one of the other two offsets has
`s ^ ((l - 1) / gcd (l - 1) M) ≡ 1 (mod l)`. -/
theorem pin_ok (h : IsMatch x y) {j p l M L : ℕ} (hj : j < 3) (hEj : ∀ r, r ∈ E x y j ↔ r = p)
    (hL : ∀ n : ℤ, (∀ q ∈ S x y, q ≠ 2 → q ≠ p → (orderOf (p : ZMod q) : ℤ) ∣ n) → (L : ℤ) ∣ n)
    (hl : l.Prime) (hl2 : l ≠ 2) (hlS : l ∉ S x y) (hpL : (p : ZMod l) ^ L = 1) (hM : 0 < M)
    {a b : ℕ} (ha : a < 3) (hb : b < 3) (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    {ba bb : List ℕ} (hba : IsBase x y a ba) (hbb : IsBase x y b bb) :
    ((lprod ba (dig M x y a) : ℕ) : ZMod l) ^ ((l - 1) / Nat.gcd (l - 1) M) = 1 ∨
    ((lprod bb (dig M x y b) : ℕ) : ZMod l) ^ ((l - 1) / Nat.gcd (l - 1) M) = 1 := by
  have := Fact.mk hl
  have hpE : p ∈ E x y j := (hEj p).2 rfl
  have hpp := (prime_dvd_of_mem_E hpE).1
  have hpS : p ∈ S x y := by
    simp only [S, Finset.mem_union]
    interval_cases j <;> simp_all
  have hpl : p ≠ l := fun e => hlS (e ▸ hpS)
  have hLe : (L : ℤ) ∣ ex x y j p := hL _ fun q hq h2 hqp => orderOf_dvd_ex h hj hEj hq h2 hqp
  -- `p ^ e ≡ 1 (mod l)`
  have hcop : Nat.Coprime p l := (Nat.coprime_primes hpp hl).2 hpl
  set u := ZMod.unitOfCoprime p hcop
  have hu : (u : ZMod l) = (p : ZMod l) := ZMod.coe_unitOfCoprime p hcop
  have huL : u ^ L = 1 := by
    apply Units.ext; simp only [Units.val_pow_eq_pow_val, hu, Units.val_one]; exact hpL
  have hue : u ^ (ex x y j p) = 1 := by
    obtain ⟨k, hk⟩ := hLe
    rw [hk, zpow_mul, zpow_natCast, huL, one_zpow]
  have hbj : IsBase x y j [p] := ⟨List.nodup_singleton p, fun r => by simp [hEj r]⟩
  have hnd : ((numE x y j [p] : ℕ) : ZMod l) = ((denE x y j [p] : ℕ) : ZMod l) := by
    simp only [numE, denE, lprod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Nat.cast_pow, ← hu, ← Units.val_pow_eq_pow_val]
    congr 1
    have : ex x y j p = ((ex x y j p).toNat : ℤ) - ((-ex x y j p).toNat : ℤ) := by omega
    rw [this, zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_one] at hue
    exact hue
  have hlD : l ∣ y - x := dvd_gap_of_num_eq_den h hj hbj hl
    (fun r hr => by simp at hr; subst hr; exact hcop) hnd
  -- `l` divides at most one of `x + a`, `x + b`
  have hnot : ¬ l ∣ x + a ∨ ¬ l ∣ x + b := by
    by_contra hcon
    push_neg at hcon
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact hl2 (offsets_of_dvd_two ha hb hlt hl hcon.1 hcon.2).1
    · exact hl2 (offsets_of_dvd_two hb ha hlt hl hcon.2 hcon.1).1
  rcases hnot with hna | hnb
  · exact Or.inl (s_pow_eq_one h ha hba hl hna hlD hM (dvd_mul_div_gcd l M))
  · exact Or.inr (s_pow_eq_one h hb hbb hl hnb hlD hM (dvd_mul_div_gcd l M))

/-- **Square test.** If every digit at offset `i` is even (`M` even), offset `i` is square. -/
theorem square_of_even_digits (h : IsMatch x y) {i : ℕ} (hi : i < 3) {bs : List ℕ}
    (hb : IsBase x y i bs) {M : ℕ} (hM : 0 < M) (hMe : 2 ∣ M)
    (hev : ∀ p ∈ bs, dig M x y i p % 2 = 0) : SquareAt x y i := by
  intro q
  by_cases hq : q ∈ bs
  · have hd := hev q hq
    unfold dig at hd
    have hM' : (2 : ℤ) ∣ (M : ℤ) := by exact_mod_cast hMe
    have hnn : 0 ≤ ex x y i q % (M : ℤ) := Int.emod_nonneg _ (by omega)
    have h1 : (((ex x y i q % (M : ℤ)).toNat : ℕ) : ℤ) = ex x y i q % M := Int.toNat_of_nonneg hnn
    have h2 : (ex x y i q % (M : ℤ)) % 2 = ex x y i q % 2 := Int.emod_emod_of_dvd _ hM'
    have h3 : (((ex x y i q % (M : ℤ)).toNat : ℕ) : ℤ) % 2 = 0 := by omega
    rw [h1, h2] at h3
    unfold ex at h3
    omega
  · rw [factorization_eq_of_not_mem_E h hi (fun hE => hq ((hb.2 q).2 hE))]

end Erdos850
