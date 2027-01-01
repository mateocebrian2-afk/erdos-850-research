import Mathlib.Data.Nat.Factorization.Basic

/-! A counterexample family for one-way support inclusion.

The fixed lower triple has two large decreases (at 2 and 3) and two large
increases (at 5 and 7) in common prime multiplicities.  The upper triples
also contain a new prime 11, so these are not Erdős–Woods solutions.
The arithmetic progression was found by CRT.  All its properties below
are checked directly by divisibility. -/

namespace Stage95

def oneWayX95 : ℕ := 134277128

def oneWayY95 (t : ℕ) : ℕ :=
  3769320287522655439046414499998 + 5067922509349427698112705062500*t

theorem oneWayIncreasing95 : StrictMono oneWayY95 := by
  intro t u h
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (by decide)) _

/-- Each lower entry divides the cube of the difference.  This implies
forward inclusion of prime supports separately at each position. -/
theorem oneWaySupport95 (t i : ℕ) (hi : i ≤ 2) :
    oneWayX95+i ∣ (oneWayY95 t - oneWayX95)^3 ∧
    ∀ p : ℕ, p.Prime → p ∣ oneWayX95+i → p ∣ oneWayY95 t+i := by
  let r : ℕ := 1461994734329506341510
  have hr : oneWayX95+i ∣ r^3 := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide
  have hd : r ∣ oneWayY95 t - oneWayX95 := by
    refine ⟨2578203737 + 3466443750*t, ?_⟩
    unfold r oneWayX95 oneWayY95
    omega
  have le : oneWayX95 ≤ oneWayY95 t := by unfold oneWayX95 oneWayY95; omega
  refine ⟨hr.trans (pow_dvd_pow_of_dvd hd 3), ?_⟩
  intro p hp hx
  have hp' := (hp.dvd_of_dvd_pow (hx.trans hr)).trans hd
  rw [show oneWayY95 t+i = oneWayX95+i + (oneWayY95 t - oneWayX95) by omega]
  exact dvd_add hx hp'

/-- Two drops from at least three to one and two rises from one to
at least six coexist for unbounded upper entries with forward inclusion.
The prime 11 witnesses failure of reverse inclusion at site zero. -/
theorem oneWay95 (t : ℕ) :
    let x := oneWayX95
    let y := oneWayY95 t
    2^27 ≤ x ∧ x < y ∧ (x+1)^2 ≤ y ∧
    (∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, p.Prime → p ∣ x+i → p ∣ y+i) ∧
    (2^3 ∣ x ∧ 2 ∣ y ∧ ¬ 2^2 ∣ y) ∧
    (3^3 ∣ x+1 ∧ 3 ∣ y+1 ∧ ¬ 3^2 ∣ y+1) ∧
    (5 ∣ x+2 ∧ ¬ 5^2 ∣ x+2) ∧ 5^6 ∣ y+2 ∧
    (7 ∣ x+1 ∧ ¬ 7^2 ∣ x+1) ∧ 7^6 ∣ y+1 ∧
    Nat.Prime 11 ∧ 11 ∣ y ∧ ¬ 11 ∣ x := by
  have shift (i d : ℕ) (hd : d ∣ 5067922509349427698112705062500) :
      d ∣ oneWayY95 t+i ↔ d ∣ oneWayY95 0+i := by
    unfold oneWayY95
    rw [add_right_comm, Nat.dvd_add_left (dvd_mul_of_dvd_left hd t), mul_zero, add_zero]
  dsimp only
  refine ⟨by decide, ?_, ?_, fun i hi => (oneWaySupport95 t i hi).2,
    ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩,
    by decide, ?_, by decide, ?_, by decide, ?_, by decide⟩
  · exact lt_of_lt_of_le (by decide : oneWayX95 < oneWayY95 0)
      (oneWayIncreasing95.monotone (Nat.zero_le t))
  · exact le_trans (by decide : (oneWayX95+1)^2 ≤ oneWayY95 0)
      (oneWayIncreasing95.monotone (Nat.zero_le t))
  · exact (shift 0 2 (by decide)).mpr (by decide)
  · exact mt (shift 0 (2^2) (by decide)).mp (by decide)
  · exact (shift 1 3 (by decide)).mpr (by decide)
  · exact mt (shift 1 (3^2) (by decide)).mp (by decide)
  · exact (shift 2 (5^6) (by decide)).mpr (by decide)
  · exact (shift 1 (7^6) (by decide)).mpr (by decide)
  · exact (shift 0 11 (by decide)).mpr (by decide)

end Stage95

#print axioms Stage95.oneWayIncreasing95
#print axioms Stage95.oneWaySupport95
#print axioms Stage95.oneWay95
