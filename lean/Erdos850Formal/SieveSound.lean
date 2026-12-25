import Erdos850Formal.SieveLemmas
import Erdos850Formal.Squares

/-!
# Soundness of `checkSet`

`checkSet_sound`: if `checkSet ps ks usePins = true`, no match has `ps` as its set of changing
primes. The proof follows the true exponent digits of a hypothetical match through every level of
the chain and shows that they pass every test, so `go` would return `true` on the true placement.
-/

namespace Erdos850.Sieve

open Erdos850

variable {x y : ℕ}

/-- The true digits of offset `j` at period `M`. -/
def tdig (x y M : ℕ) (pl : Placement) (j : Fin 3) : List ℕ := (pl.b j).map (dig M x y j)

/-- The candidate record of the true digits. -/
def tcand (x y : ℕ) (pl : Placement) (pins : Pins) (lv : Level) (j : Fin 3) : Cand :=
  { ds := tdig x y lv.m pl j
    sq := (tdig x y lv.m pl j).all (· % 2 == 0)
    auxv := lv.aux.map (ppmL (pl.b j) (tdig x y lv.m pl j))
    shv := lv.shared.map fun p => ppm (pl.b j) (tdig x y lv.m pl j) (p * p)
    pin0 := if j = 0 then [] else (pins 0).map (powRes (pl.b j) (tdig x y lv.m pl j) lv.m)
    pin1 := if j = 1 then [] else (pins 1).map (powRes (pl.b j) (tdig x y lv.m pl j) lv.m)
    pin2 := if j = 2 then [] else (pins 2).map (powRes (pl.b j) (tdig x y lv.m pl j) lv.m) }

/-- The placement lists the changing primes of each offset. -/
structure GoodPl (x y : ℕ) (ps : List ℕ) (pl : Placement) : Prop where
  base : ∀ j : Fin 3, IsBase x y j (pl.b j)
  set : ∀ p, p ∈ ps ↔ p ∈ S x y

/-- Hypotheses on a level. -/
structure LevelOK (ps : List ℕ) (lv : Level) : Prop where
  pos : 0 < lv.step
  dvd : lv.step ∣ lv.m
  mpos : 0 < lv.m
  even : 2 ∣ lv.m
  aux : ∀ l ∈ lv.aux, l.Prime ∧ 3 ≤ l ∧ l ∉ ps ∧ l - 1 ∣ lv.m
  shared : ∀ p ∈ lv.shared, p ∈ ps ∧ p ≠ 2 ∧ p * (p - 1) ∣ lv.m

/-- Hypotheses on the pinned primes. -/
def PinsOK (x y : ℕ) (ps : List ℕ) (pl : Placement) (pins : Pins) : Prop :=
  ∀ j : Fin 3, pins j ≠ [] → ∃ p L : ℕ, pl.b j = [p] ∧
    (∀ n : ℤ, (∀ q ∈ S x y, q ≠ 2 → q ≠ p → (orderOf (p : ZMod q) : ℤ) ∣ n) → (L : ℤ) ∣ n) ∧
    ∀ l ∈ pins j, l.Prime ∧ 3 ≤ l ∧ l ∉ ps ∧ (p : ZMod l) ^ L = 1

lemma contains_iff {l : List ℕ} {a : ℕ} : l.contains a = true ↔ a ∈ l := by simp

/-- `powRes` from a congruence. -/
lemma powRes_of_zmod (bs : List ℕ) (f : ℕ → ℕ) (m p : ℕ)
    (h : ((lprod bs f : ℕ) : ZMod p) ^ ((p - 1) / Nat.gcd (p - 1) m) = 1) :
    powRes bs (bs.map f) m p = true := by
  simp only [powRes, ppmL_eq, ppm_map, powMod_eq, beq_iff_eq]
  rw [← Nat.pow_mod]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by push_cast; exact h)

/-- The unary tests hold for the true digits. -/
theorem unary_true (h : IsMatch x y) {ps : List ℕ} {pl : Placement} (hg : GoodPl x y ps pl)
    {M : ℕ} (hM : 0 < M) (hMe : 2 ∣ M) (j : Fin 3) :
    unaryOK ps pl M j (tdig x y M pl j) = true := by
  have hj : (j : ℕ) < 3 := j.isLt
  simp only [unaryOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨fun p hp => ?_, ?_⟩
  · by_cases hp2 : p = 2
    · left; left; exact hp2
    by_cases hpb : p ∈ pl.b j
    · left; right; exact contains_iff.2 hpb
    right
    have hpS := (hg.set p).1 hp
    -- `p` changes at another offset
    obtain ⟨i, hi, hij, hpE⟩ : ∃ i, i < 3 ∧ i ≠ (j : ℕ) ∧ p ∈ E x y i := by
      have hpj : p ∉ E x y j := fun hE => hpb (((hg.base j).2 p).2 hE)
      simp only [S, Finset.mem_union] at hpS
      rcases hpS with (h0 | h1) | h2
      · exact ⟨0, by norm_num, fun e => hpj (by rw [← e]; exact h0), h0⟩
      · exact ⟨1, by norm_num, fun e => hpj (by rw [← e]; exact h1), h1⟩
      · exact ⟨2, by norm_num, fun e => hpj (by rw [← e]; exact h2), h2⟩
    exact powRes_of_zmod _ _ _ _ (changing_ok h hi hj hij hpE hp2 (hg.base j) hM)
  · by_cases hc : (decide (j = 1) = true ∧ ps.contains 2 = true) ∧ (!(pl.b 1).contains 2) = true
    · rw [if_pos hc]
      simp only [decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨hj1, h2⟩, h21⟩ := hc
      subst hj1
      have h2S := (hg.set 2).1 (contains_iff.1 h2)
      have h21' : 2 ∉ E x y 1 := fun hE => by
        have := contains_iff.2 (((hg.base 1).2 2).2 hE)
        simp_all
      have key := s1_mod_four h h2S h21' (hg.base 1) hM hMe
      have e0 : (pl.b 0).contains 2 = true ↔ 2 ∈ E x y 0 := by
        rw [contains_iff]; exact (hg.base 0).2 2
      have e2 : (pl.b 2).contains 2 = true ↔ 2 ∈ E x y 2 := by
        rw [contains_iff]; exact (hg.base 2).2 2
      simp only [tdig, ppm_map, beq_iff_eq, Fin.isValue, Fin.val_one]
      by_cases hb : 2 ∈ E x y 0 ∧ 2 ∈ E x y 2
      · have hc2 : (pl.b 0).contains 2 = true ∧ (pl.b 2).contains 2 = true :=
          ⟨e0.2 hb.1, e2.2 hb.2⟩
        rw [if_pos hc2]
        rw [if_pos hb] at key
        have := mod_eq_of_cast_eq (show ((lprod (pl.b 1) (dig M x y 1) : ℕ) : ZMod 4) =
          ((3 : ℕ) : ZMod 4) by simpa using key)
        simpa using this
      · have hc2 : ¬ ((pl.b 0).contains 2 = true ∧ (pl.b 2).contains 2 = true) :=
          fun ⟨a, b⟩ => hb ⟨e0.1 a, e2.1 b⟩
        rw [if_neg hc2]
        rw [if_neg hb] at key
        have := mod_eq_of_cast_eq (show ((lprod (pl.b 1) (dig M x y 1) : ℕ) : ZMod 4) =
          ((1 : ℕ) : ZMod 4) by simpa using key)
        simpa using this
    · rw [if_neg hc]

/-- The true digits of offset `j` at period `m` lift those at period `step`. -/
theorem tdig_mem_lifts {step m : ℕ} (hs : 0 < step) (hd : step ∣ m) (hm : 0 < m)
    (pl : Placement) (j : Fin 3) :
    tdig x y m pl j ∈ lifts step (m / step) (tdig x y step pl j) := by
  apply mem_lifts
  intro p _
  simp only [dig]
  generalize ex x y (j : ℕ) p = e
  have hs' : (0 : ℤ) < step := by exact_mod_cast hs
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hdz : (step : ℤ) ∣ (m : ℤ) := by exact_mod_cast hd
  have h1 : (e % (m : ℤ)) % step = e % step := Int.emod_emod_of_dvd e hdz
  have n1 : 0 ≤ e % (m : ℤ) := Int.emod_nonneg _ (by omega)
  have n2 : 0 ≤ e % (step : ℤ) := Int.emod_nonneg _ (by omega)
  have l1 : e % (m : ℤ) < m := Int.emod_lt_of_pos _ hm'
  have h3 : 0 ≤ (e % (m : ℤ)) / step := Int.ediv_nonneg n1 (by omega)
  refine ⟨((e % (m : ℤ)) / step).toNat, ?_, ?_⟩
  · have : (e % (m : ℤ)) / step < (m : ℤ) / step := by
      obtain ⟨k, hk⟩ := hdz
      rw [hk, Int.mul_ediv_cancel_left _ (by omega)]
      rw [Int.ediv_lt_iff_lt_mul hs']
      rw [hk] at l1; linarith
    have h2 : ((m / step : ℕ) : ℤ) = (m : ℤ) / step := by push_cast; rfl
    omega
  · have := Int.mul_ediv_add_emod (e % (m : ℤ)) step
    rw [h1] at this
    have h4 : (((e % (m : ℤ)) / step).toNat : ℤ) = (e % (m : ℤ)) / step := Int.toNat_of_nonneg h3
    have h5 : (step : ℤ) * (((e % (m : ℤ)) / step).toNat : ℤ) = step * ((e % (m : ℤ)) / step) := by
      rw [h4]
    omega

theorem tcand_mem_cands (h : IsMatch x y) {ps : List ℕ} {pl : Placement} (hg : GoodPl x y ps pl)
    (pins : Pins) {lv : Level} (hlv : LevelOK ps lv) (j : Fin 3) :
    tcand x y pl pins lv j ∈ cands ps pl pins lv j (tdig x y lv.step pl j) := by
  unfold cands
  rw [List.mem_map]
  refine ⟨tdig x y lv.m pl j, List.mem_filter.2 ⟨tdig_mem_lifts hlv.pos hlv.dvd hlv.mpos pl j,
    unary_true h hg hlv.mpos hlv.even j⟩, rfl⟩

lemma tdig_all_even {M : ℕ} {pl : Placement} {j : Fin 3}
    (h : ((tdig x y M pl j).all (· % 2 == 0)) = true) : ∀ p ∈ pl.b j, dig M x y j p % 2 = 0 := by
  intro p hp
  simp only [tdig, List.all_eq_true, List.mem_map, beq_iff_eq] at h
  exact h _ ⟨p, hp, rfl⟩

/-- The test at an outside prime, on residues. -/
lemma auxOK_of_zmod {q A B C : ℕ} (hq3 : 3 ≤ q)
    (hid : 2 * (A : ZMod q) * C - A * B - B * C - A - C + 2 * B = 0)
    (h01 : (A : ZMod q) = B → (A : ZMod q) = 1) (h02 : (A : ZMod q) = C → (A : ZMod q) = 1)
    (h12 : (B : ZMod q) = C → (B : ZMod q) = 1) :
    auxOK q (A % q) (B % q) (C % q) = true := by
  have hq1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  have cast_mod : ∀ n : ℕ, ((n % q : ℕ) : ZMod q) = n := fun n => ZMod.natCast_mod n q
  have one : ∀ a b : ℕ, (a % q = b % q → ((a : ZMod q) = b → (a : ZMod q) = 1)) →
      (a % q != b % q || a % q == 1) = true := by
    intro a b hab
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    by_cases he : a % q = b % q
    · right
      have := hab he ((ZMod.natCast_eq_natCast_iff' a b q).2 he)
      have := mod_eq_of_cast_eq (show ((a : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) by simpa using this)
      rwa [hq1] at this
    · left; exact he
  simp only [auxOK, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨one A B (fun _ => h01), one A C (fun _ => h02)⟩, one B C (fun _ => h12)⟩, ?_⟩
  apply mod_eq_of_cast_eq
  push_cast
  simp only [cast_mod]
  linear_combination hid

/-- Integer divisibility to residues. -/
lemma mod_eq_of_int_dvd {a b n : ℕ} (h : (n : ℤ) ∣ (a : ℤ) - b) : a % n = b % n := by
  have : Nat.ModEq n a b := Nat.modEq_iff_dvd.2 (by rw [← neg_sub, dvd_neg]; exact h)
  exact this

/-- The test modulo `p ^ 2`, on residues. -/
lemma sharedOK_of_dvd {p A B C : ℕ} (i : Fin 3)
    (h0 : i = 0 → ((p : ℤ) ^ 2) ∣ ((1 : ℤ) - 0) * ((B : ℤ) - 1) - ((2 : ℤ) - 0) * ((C : ℤ) - 1))
    (h1 : i = 1 → ((p : ℤ) ^ 2) ∣ ((0 : ℤ) - 1) * ((A : ℤ) - 1) - ((2 : ℤ) - 1) * ((C : ℤ) - 1))
    (h2 : i = 2 → ((p : ℤ) ^ 2) ∣ ((0 : ℤ) - 2) * ((A : ℤ) - 1) - ((1 : ℤ) - 2) * ((B : ℤ) - 1)) :
    sharedOK p i (A % (p * p)) (B % (p * p)) (C % (p * p)) = true := by
  have hp2 : ((p * p : ℕ) : ℤ) = (p : ℤ) ^ 2 := by push_cast; ring
  fin_cases i
  · have key := mod_eq_of_int_dvd (a := B + 1) (b := 2 * C) (n := p * p)
      (by rw [hp2]; push_cast; convert h0 rfl using 1; ring)
    show ((B % (p * p) + 1) % (p * p) == (2 * (C % (p * p))) % (p * p)) = true
    rw [beq_iff_eq, Nat.mod_add_mod, Nat.mul_mod_mod]; exact key
  · have key := mod_eq_of_int_dvd (a := A + C) (b := 2) (n := p * p)
      (by rw [hp2]; push_cast; rw [← dvd_neg]; convert h1 rfl using 1; ring)
    show ((A % (p * p) + C % (p * p)) % (p * p) == 2 % (p * p)) = true
    rw [beq_iff_eq, ← Nat.add_mod]; exact key
  · have key := mod_eq_of_int_dvd (a := 2 * A) (b := B + 1) (n := p * p)
      (by rw [hp2]; push_cast; rw [← dvd_neg]; convert h2 rfl using 1; ring)
    show ((2 * (A % (p * p))) % (p * p) == (B % (p * p) + 1) % (p * p)) = true
    rw [beq_iff_eq, Nat.mul_mod_mod, Nat.mod_add_mod]; exact key

/-- The owner of an odd changing prime is the offset where it changes. -/
lemma owner_eq {ps : List ℕ} {pl : Placement} (hg : GoodPl x y ps pl) {p : ℕ} {i : Fin 3}
    (hpi : p ∈ pl.b i) (hodd : p ≠ 2) : owner pl p = i := by
  have uniq : ∀ k : Fin 3, p ∈ pl.b k → k = i := by
    intro k hk
    have h1 := ((hg.base k).2 p).1 hk
    have h2 := ((hg.base i).2 p).1 hpi
    exact Fin.ext (eq_of_mem_E_of_odd k.isLt i.isLt h1 h2 hodd)
  unfold owner
  split_ifs with h0 h1
  · exact uniq 0 (contains_iff.1 h0)
  · exact uniq 1 (contains_iff.1 h1)
  · fin_cases i
    · exact absurd (contains_iff.2 hpi) h0
    · exact absurd (contains_iff.2 hpi) h1
    · rfl

/-- The pinned-prime test holds for the true digits. -/
lemma pin_true (h : IsMatch x y) {ps : List ℕ} {pl : Placement} (hg : GoodPl x y ps pl)
    {pins : Pins} (hpins : PinsOK x y ps pl pins) {lv : Level} (hlv : LevelOK ps lv)
    (k a b : Fin 3) (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b) (hne : pins k ≠ []) :
    ∀ l ∈ pins k, (powRes (pl.b a) (tdig x y lv.m pl a) lv.m l ||
      powRes (pl.b b) (tdig x y lv.m pl b) lv.m l) = true := by
  obtain ⟨p, L, hbk, hL, hls⟩ := hpins k hne
  intro l hl
  obtain ⟨hlp, hl3, hlps, hpL⟩ := hls l hl
  have hEk : ∀ r, r ∈ E x y k ↔ r = p := by
    intro r; rw [← (hg.base k).2 r, hbk]; simp
  have hlS : l ∉ S x y := fun hS => hlps ((hg.set l).2 hS)
  have hab' : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
  have hka' : (k : ℕ) ≠ a := fun e => hka (Fin.ext e)
  have hkb' : (k : ℕ) ≠ b := fun e => hkb (Fin.ext e)
  rcases pin_ok h k.isLt hEk hL hlp (by omega) hlS hpL hlv.mpos a.isLt b.isLt hab' hka' hkb'
      (hg.base a) (hg.base b) with h1 | h1
  · simp [tdig, powRes_of_zmod _ _ _ _ h1]
  · simp [tdig, powRes_of_zmod _ _ _ _ h1]

/-- The joint tests hold for the true triple. -/
theorem joint_true (h : IsMatch x y) {ps : List ℕ} {pl : Placement} (hg : GoodPl x y ps pl)
    {pins : Pins} (hpins : PinsOK x y ps pl pins) {lv : Level} (hlv : LevelOK ps lv) :
    jointOK pl pins lv (tcand x y pl pins lv 0) (tcand x y pl pins lv 1)
      (tcand x y pl pins lv 2) = true := by
  have hM := hlv.mpos
  have hMe := hlv.even
  set M := lv.m
  have sq : ∀ j : Fin 3, (tcand x y pl pins lv j).sq = true → SquareAt x y j := fun j hj =>
    square_of_even_digits h j.isLt (hg.base j) hM hMe (tdig_all_even hj)
  simp only [jointOK, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- at most one square offset
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [Bool.and_eq_false_iff] <;> by_contra hc <;> push_neg at hc
    · exact not_two_square h (i := 0) (j := 1) (by norm_num) (by norm_num)
        (sq 0 (by simpa using hc.1)) (sq 1 (by simpa using hc.2))
    · exact not_two_square h (i := 0) (j := 2) (by norm_num) (by norm_num)
        (sq 0 (by simpa using hc.1)) (sq 2 (by simpa using hc.2))
    · exact not_two_square h (i := 1) (j := 2) (by norm_num) (by norm_num)
        (sq 1 (by simpa using hc.1)) (sq 2 (by simpa using hc.2))
  · -- outside primes
    simp only [tcand, tdig, ppmL_eq, ppm_map, zip_map_map, zip_self_map, List.all_map,
      List.all_eq_true, Function.comp]
    intro l hl
    obtain ⟨hlp, hl3, hlps, hlM⟩ := hlv.aux l hl
    have hlS : l ∉ S x y := fun hS => hlps ((hg.set l).2 hS)
    have hl2 : l ≠ 2 := by omega
    obtain ⟨hid, h01, h02, h12⟩ := outside_ok h hlp hl2 hlS hM hlM (hg.base 0) (hg.base 1) (hg.base 2)
    exact auxOK_of_zmod hl3 hid h01 h02 h12
  · -- squares of changing primes
    simp only [tcand, tdig, ppm_map, zip_map_map, zip_self_map, List.all_map, List.all_eq_true,
      Function.comp]
    intro p hp
    obtain ⟨hpps, hp2, hpM⟩ := hlv.shared p hp
    have hpS := (hg.set p).1 hpps
    obtain ⟨i, hpi⟩ : ∃ i : Fin 3, p ∈ pl.b i := by
      simp only [S, Finset.mem_union] at hpS
      rcases hpS with (h0 | h1) | h2
      · exact ⟨0, ((hg.base 0).2 p).2 h0⟩
      · exact ⟨1, ((hg.base 1).2 p).2 h1⟩
      · exact ⟨2, ((hg.base 2).2 p).2 h2⟩
    rw [owner_eq hg hpi hp2]
    have hpE := ((hg.base i).2 p).1 hpi
    apply sharedOK_of_dvd i
    · intro hi; subst hi
      exact shared_cong h (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hpE hp2 (hg.base 1) (hg.base 2) hM hpM
    · intro hi; subst hi
      exact shared_cong h (i := 1) (j := 0) (k := 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hpE hp2 (hg.base 0) (hg.base 2) hM hpM
    · intro hi; subst hi
      exact shared_cong h (i := 2) (j := 0) (k := 1) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hpE hp2 (hg.base 0) (hg.base 1) hM hpM
  -- pinned primes, one pure offset at a time
  · rw [Bool.or_eq_true]
    by_cases hne : pins 0 = []
    · left; simp [hne]
    · right
      have := pin_true h hg hpins hlv 0 1 2 (by decide) (by decide) (by decide) hne
      simp only [tcand, if_neg (show ¬ ((1 : Fin 3) = 0) by decide),
        if_neg (show ¬ ((2 : Fin 3) = 0) by decide), zip_map_map, List.all_map,
        List.all_eq_true, Function.comp]
      exact this
  · rw [Bool.or_eq_true]
    by_cases hne : pins 1 = []
    · left; simp [hne]
    · right
      have := pin_true h hg hpins hlv 1 0 2 (by decide) (by decide) (by decide) hne
      simp only [tcand, if_neg (show ¬ ((0 : Fin 3) = 1) by decide),
        if_neg (show ¬ ((2 : Fin 3) = 1) by decide), zip_map_map, List.all_map,
        List.all_eq_true, Function.comp]
      exact this
  · rw [Bool.or_eq_true]
    by_cases hne : pins 2 = []
    · left; simp [hne]
    · right
      have := pin_true h hg hpins hlv 2 0 1 (by decide) (by decide) (by decide) hne
      simp only [tcand, if_neg (show ¬ ((0 : Fin 3) = 2) by decide),
        if_neg (show ¬ ((1 : Fin 3) = 2) by decide), zip_map_map, List.all_map,
        List.all_eq_true, Function.comp]
      exact this

/-- The centre condition of the indexed join holds for the true triple. -/
theorem centre_true (h : IsMatch x y) {ps : List ℕ} {pl : Placement} (hg : GoodPl x y ps pl)
    {pins : Pins} (hpins : PinsOK x y ps pl pins) {lv : Level} (hlv : LevelOK ps lv) :
    ∀ q rest, lv.aux = q :: rest →
      (centre q ((tcand x y pl pins lv 0).auxv.headD 0) ((tcand x y pl pins lv 2).auxv.headD 0)
          = none ∨
        centre q ((tcand x y pl pins lv 0).auxv.headD 0) ((tcand x y pl pins lv 2).auxv.headD 0)
          = some ((tcand x y pl pins lv 1).auxv.headD 0)) ∧
      (tcand x y pl pins lv 1).auxv.headD 0 < q := by
  intro q rest hq
  obtain ⟨hqp, hq3, -, -⟩ := hlv.aux q (by rw [hq]; simp)
  have hj := joint_true h hg hpins hlv
  simp only [jointOK, Bool.and_eq_true] at hj
  have haux := hj.1.1.1.1.2
  simp only [tcand, hq, List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
    List.headD_cons, ppmL_eq] at haux ⊢
  have hlt : ∀ (bs ds : List ℕ), ppm bs ds q < q := by
    intro bs ds
    cases bs <;> cases ds <;> simp only [ppm] <;> exact Nat.mod_lt _ (by omega)
  exact ⟨centre_spec hqp hq3 (hlt _ _) (hlt _ _) (hlt _ _) haux.1, hlt _ _⟩

lemma tri_tdig (M : ℕ) (pl : Placement) :
    tri (tdig x y M pl 0) (tdig x y M pl 1) (tdig x y M pl 2) = tdig x y M pl := by
  funext j; fin_cases j <;> rfl

/-- Invariant on the remaining chain. -/
def ChainOK (ks : List ℕ) (step : ℕ) : Prop :=
  0 < step ∧ (∀ k ∈ ks, 0 < k) ∧ (2 ∣ step ∨ ks.head? = some 2)

lemma levelOK_head (ps : List ℕ) {k : ℕ} {ks : List ℕ} {step : ℕ} (hc : ChainOK (k :: ks) step) :
    LevelOK ps ⟨step * k, step, (List.range (1441 + 1)).filter fun l =>
      3 ≤ l && isPrimeB l && !ps.contains l && step * k % (l - 1) == 0 && step % (l - 1) != 0,
      ps.filter fun p => p != 2 && step * k % (p * (p - 1)) == 0 && step % (p * (p - 1)) != 0⟩ := by
  obtain ⟨hs, hk, h2⟩ := hc
  have hk0 := hk k (by simp)
  refine ⟨hs, Dvd.intro k rfl, Nat.mul_pos hs hk0, ?_, ?_, ?_⟩
  · rcases h2 with h2 | h2
    · exact Dvd.dvd.mul_right h2 k
    · simp at h2; subst h2; exact Dvd.intro_left step rfl
  · intro l hl
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq] at hl
    obtain ⟨-, ⟨⟨⟨⟨h3, hp⟩, hc⟩, hm⟩, -⟩⟩ := hl
    refine ⟨isPrimeB_sound hp, h3, fun hmem => absurd hmem (by simpa using hc),
      Nat.dvd_of_mod_eq_zero hm⟩
  · intro p hp
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hp
    exact ⟨hp.1, hp.2.1.1, Nat.dvd_of_mod_eq_zero hp.2.1.2⟩

/-- The true path survives every level. -/
theorem go_true (h : IsMatch x y) {ps : List ℕ} {pl : Placement} (hg : GoodPl x y ps pl)
    {pins : Pins} (hpins : PinsOK x y ps pl pins) :
    ∀ (ks : List ℕ) (step : ℕ), ChainOK ks step →
      go ps pl pins (buildLevels ps 1441 ks step) (tdig x y step pl) = true := by
  intro ks
  induction ks with
  | nil => intro step _; simp [buildLevels, go]
  | cons k ks ih =>
    intro step hc
    have hlv := levelOK_head ps hc
    simp only [buildLevels, go]
    apply joinAny_of (tcand_mem_cands h hg pins hlv 0) (tcand_mem_cands h hg pins hlv 1)
      (tcand_mem_cands h hg pins hlv 2) (joint_true h hg hpins hlv) _
      (centre_true h hg hpins hlv)
    have := ih (step * k) ⟨Nat.mul_pos hc.1 (hc.2.1 k (by simp)),
      fun k' hk' => hc.2.1 k' (by simp [hk']), Or.inl hlv.even⟩
    simpa [tcand, tri_tdig] using this

/-! ### Pinned primes -/

lemma isOrd_spec {p q o : ℕ} (h : isOrd p q o = true) : orderOf (p : ZMod q) = o := by
  simp only [isOrd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq, powMod_eq] at h
  obtain ⟨⟨ho, hpow⟩, hall⟩ := h
  have hq1 : q ≠ 1 := by
    rintro rfl; rw [Nat.mod_one] at hpow; exact absurd hpow (by norm_num)
  have one : ∀ n, p ^ n % q = 1 ↔ (p : ZMod q) ^ n = 1 := by
    intro n
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff',
      Nat.one_mod_eq_one.2 hq1]
  apply orderOf_eq_of_pow_and_pow_div_prime ho ((one o).1 hpow)
  intro r hr hro hpr
  rcases hall r (by have := Nat.le_of_dvd ho hro; omega) with (h1 | h1) | h1
  · exact absurd h1 (by have := hr.two_le; omega)
  · exact h1 (Nat.mod_eq_zero_of_dvd hro)
  · exact h1 ((one _).2 hpr)

lemma foldl_pinStep_zero (p : ℕ) (qs : List ℕ) : qs.foldl (pinStep p) 0 = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [pinStep, ih]

lemma pinL_fold_spec (p : ℕ) : ∀ (qs : List ℕ) (acc : ℕ), qs.foldl (pinStep p) acc ≠ 0 →
    ∀ n : ℤ, (acc : ℤ) ∣ n → (∀ q ∈ qs, (orderOf (p : ZMod q) : ℤ) ∣ n) →
      ((qs.foldl (pinStep p) acc : ℕ) : ℤ) ∣ n := by
  intro qs
  induction qs with
  | nil => intro acc _ n hacc _; simpa using hacc
  | cons q qs ih =>
    intro acc hne n hacc hq
    simp only [List.foldl_cons] at hne ⊢
    by_cases hs : (acc != 0 && isOrd p q (ordMod p q)) = true
    · have hstep : pinStep p acc q = Nat.lcm acc (ordMod p q) := by simp [pinStep, hs]
      rw [hstep] at hne ⊢
      apply ih _ hne n _ (fun r hr => hq r (by simp [hr]))
      simp only [Bool.and_eq_true] at hs
      have ho := isOrd_spec hs.2
      have h1 : (ordMod p q : ℤ) ∣ n := by rw [← ho]; exact hq q (by simp)
      rw [Int.natCast_dvd] at hacc h1 ⊢
      exact Nat.lcm_dvd hacc h1
    · have hstep : pinStep p acc q = 0 := by simp [pinStep, hs]
      rw [hstep, foldl_pinStep_zero] at hne
      exact absurd rfl hne

lemma pinL_spec {ps : List ℕ} {p : ℕ} (hS : ∀ q, q ∈ ps ↔ q ∈ S x y) (hL : pinL ps p ≠ 0) :
    ∀ n : ℤ, (∀ q ∈ S x y, q ≠ 2 → q ≠ p → (orderOf (p : ZMod q) : ℤ) ∣ n) →
      ((pinL ps p : ℕ) : ℤ) ∣ n := by
  intro n hn
  apply pinL_fold_spec p _ 1 hL n (by simp)
  intro q hq
  simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
  exact hn q ((hS q).1 hq.1) hq.2.1 hq.2.2

lemma pinsOf_ok {ps : List ℕ} {pl : Placement} {usePins : Bool} (hS : ∀ q, q ∈ ps ↔ q ∈ S x y) :
    PinsOK x y ps pl (pinsOf (if usePins then pinTable ps else []) pl usePins) := by
  intro j hne
  have hj : pinsOf (if usePins then pinTable ps else []) pl usePins j =
      pinsAt (if usePins then pinTable ps else []) pl usePins j := by
    unfold pinsOf; rw [tri_self (pinsAt _ pl usePins)]
  rw [hj] at hne ⊢
  unfold pinsAt at hne ⊢
  split at hne
  · rename_i p hb
    refine ⟨p, pinL ps p, hb, ?_⟩
    -- the table entry for `p`
    have hlook : ∀ l ∈ ((pinTable ps).find? (·.1 == p)).map Prod.snd |>.getD [],
        l ∈ pinList ps ((List.range 5000).filter fun l => 3 ≤ l && !ps.contains l && isPrimeB l)
          p 64 := by
      intro l hl
      cases hf : (pinTable ps).find? (·.1 == p) with
      | none => simp [hf] at hl
      | some e =>
        simp only [hf, Option.map_some, Option.getD_some] at hl
        have hmem := List.mem_of_find?_eq_some hf
        have hkey := List.find?_some hf
        simp only [beq_iff_eq] at hkey
        simp only [pinTable, List.mem_map] at hmem
        obtain ⟨p', -, rfl⟩ := hmem
        simp only at hkey hl
        subst hkey; exact hl
    simp only [if_true] at hne ⊢
    have hne' : pinL ps p ≠ 0 := by
      intro h0
      apply hne
      cases hf : (pinTable ps).find? (·.1 == p) with
      | none => simp [hf]
      | some e =>
        have hmem := List.mem_of_find?_eq_some hf
        have hkey := List.find?_some hf
        simp only [beq_iff_eq] at hkey
        simp only [pinTable, List.mem_map] at hmem
        obtain ⟨p', -, rfl⟩ := hmem
        simp only at hkey
        subst hkey
        simp [pinList, h0]
    refine ⟨pinL_spec hS hne', fun l hl => ?_⟩
    have hl' := hlook l hl
    simp only [pinList, beq_iff_eq, hne', if_false] at hl'
    have hl'' := List.mem_of_mem_take hl'
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', beq_iff_eq, powMod_eq] at hl''
    obtain ⟨⟨-, ⟨h3, hc⟩, hp⟩, hpow⟩ := hl''
    refine ⟨isPrimeB_sound hp, h3, fun hmem => absurd hmem (by simpa using hc), ?_⟩
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hpow,
      Nat.one_mod_eq_one.2 (by omega)]
  · exact absurd rfl hne

/-! ### The true placement -/

/-- The code of `p` in the true placement. -/
def tcode (x y p : ℕ) : ℕ :=
  if p ∈ E x y 0 ∧ p ∈ E x y 2 then 3 else if p ∈ E x y 0 then 0 else if p ∈ E x y 1 then 1 else 2

lemma not_mem_E_pair (h : IsMatch x y) {p i j : ℕ} (hi : i < 3) (hj : j < 3) (hij : i < j)
    (hpi : p ∈ E x y i) (hpj : p ∈ E x y j) : i = 0 ∧ j = 2 := by
  obtain ⟨hp, hdi⟩ := prime_dvd_of_mem_E hpi
  obtain ⟨-, hdj⟩ := prime_dvd_of_mem_E hpj
  have := offsets_of_dvd_two hi hj hij hp hdi hdj
  exact ⟨this.2.1, this.2.2⟩

lemma onOffset_tcode (h : IsMatch x y) {p : ℕ} (hp : p ∈ S x y) (j : Fin 3) :
    onOffset (tcode x y p) j = true ↔ p ∈ E x y j := by
  have n01 : p ∈ E x y 0 → p ∉ E x y 1 := fun a b =>
    absurd (not_mem_E_pair h (by norm_num) (by norm_num) (by norm_num : 0 < 1) a b).2 (by norm_num)
  have n12 : p ∈ E x y 1 → p ∉ E x y 2 := fun a b =>
    absurd (not_mem_E_pair h (by norm_num) (by norm_num) (by norm_num : 1 < 2) a b).1 (by norm_num)
  have hS : p ∈ E x y 0 ∨ p ∈ E x y 1 ∨ p ∈ E x y 2 := by
    simp only [S, Finset.mem_union] at hp; tauto
  unfold tcode onOffset
  fin_cases j <;> simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceFinMk,
    Fin.val_ofNat] <;> split_ifs with h1 h2 h3 <;> simp_all <;> tauto

lemma tcode_lt (h : IsMatch x y) {p : ℕ} : tcode x y p < if p = 2 then 4 else 3 := by
  unfold tcode
  split_ifs with h1 h2 h3 h4 h5 <;> try omega
  exact absurd (eq_of_mem_E_of_odd (by norm_num) (by norm_num) h1.1 h1.2 h2) (by norm_num)

lemma nodupB_spec {l : List ℕ} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.2 ⟨by simpa using h.1, ih h.2⟩

/-- **Soundness of the checker.** If `checkSet ps ks usePins = true`, no match has exactly the
primes of `ps` as its changing primes. -/
theorem checkSet_sound {ps ks : List ℕ} {usePins : Bool} (hc : checkSet ps ks usePins = true)
    (h : IsMatch x y) (hS : ∀ p, p ∈ ps ↔ p ∈ S x y) : False := by
  unfold checkSet at hc
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hnd, hhead⟩, hpos⟩, hall⟩ := hc
  have hnd := nodupB_spec hnd
  set cs := ps.map (tcode x y)
  have hcs : cs ∈ codes ps := mem_codes ps (tcode x y) fun p _ => tcode_lt h
  set pl := placementOf ps cs with hpl_def
  have hb : ∀ j : Fin 3, pl.b j = ps.filter fun p => onOffset (tcode x y p) j :=
    placementOf_map ps (tcode x y)
  have hg : GoodPl x y ps pl := by
    refine ⟨fun j => ⟨by rw [hb j]; exact hnd.filter _, fun p => ?_⟩, hS⟩
    rw [hb j, List.mem_filter]
    constructor
    · rintro ⟨hp, ho⟩; exact (onOffset_tcode h ((hS p).1 hp) j).1 ho
    · intro hE
      have hpS : p ∈ S x y := by
        simp only [S, Finset.mem_union]
        fin_cases j <;> simp_all
      exact ⟨(hS p).2 hpS, (onOffset_tcode h hpS j).2 hE⟩
  have hne : ∀ j : Fin 3, (pl.b j).isEmpty = false := by
    intro j
    obtain ⟨p, hp, -⟩ := exists_increase h j.isLt
    have := ((hg.base j).2 p).2 hp
    cases hl : pl.b j with
    | nil => simp [hl] at this
    | cons _ _ => rfl
  have hgo := hall cs hcs
  rw [← hpl_def] at hgo
  simp only [hne, Bool.false_eq_true, false_or] at hgo
  have htrue := go_true h hg (pinsOf_ok (usePins := usePins) (pl := pl) hS) ks 1
    ⟨by norm_num, hpos, Or.inr hhead⟩
  have hinit : tdig x y 1 pl = fun j => (pl.b j).map fun _ => 0 := by
    funext j
    unfold tdig
    apply List.map_congr_left
    intro p _
    simp [dig, Int.emod_one]
  rw [hinit] at htrue
  unfold levelsOf at hgo
  rw [htrue] at hgo
  exact Bool.noConfusion hgo

end Erdos850.Sieve
