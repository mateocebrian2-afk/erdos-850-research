import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Separation from a congruence of powers

If the group of units modulo an odd prime power has order sharing
at most a factor of two with the exponent, equality of the powers
forces equality up to sign. Odd representatives give a strict bound.
-/

namespace Range850.Power

/-- The factor containing the prime receives its full multiplicity. -/
theorem square_factor {p b A B : ℕ} (hp : p.Prime) (op : Odd p)
    (hAB : B < A) (ha : ¬ p ∣ A)
    (h : p^b ∣ A^2 - B^2) : p^b ∣ A-B ∨ p^b ∣ A+B := by
  rw [Nat.sq_sub_sq] at h
  by_cases hs : p ∣ A+B
  · have hn : ¬ p ∣ A-B := by
      intro hd
      have hh := dvd_add hs hd
      rw [show A+B+(A-B) = 2*A by omega] at hh
      have ht := Nat.coprime_two_right.mpr op
      exact ha (ht.dvd_of_dvd_mul_left hh)
    exact Or.inr ((hp.coprime_pow_of_not_dvd hn).symm.dvd_of_dvd_mul_right h)
  · exact Or.inl ((hp.coprime_pow_of_not_dvd hs).symm.dvd_of_dvd_mul_left h)

/-- An even nonzero multiple of an odd prime power is at least twice as large. -/
theorem separation_two {p b A B : ℕ} (hp : p.Prime) (op : Odd p)
    (oA : Odd A) (oB : Odd B) (hAB : B < A) (ha : ¬ p ∣ A)
    (h : p^b ∣ A^2 - B^2) : p^b < A := by
  have h1 := Nat.odd_iff.mp oA
  have h2 := Nat.odd_iff.mp oB
  rcases square_factor hp op hAB ha h with hd|hd
  · have := Nat.le_of_dvd (show 0 < A-B by omega) hd
    omega
  · have hc : Nat.Coprime 2 (p^b) := Nat.coprime_two_left.mpr op.pow
    have hh := hc.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ A+B) hd
    have := Nat.le_of_dvd (show 0 < A+B by omega) hh
    omega

private theorem unit_pow {n X : ℕ} (hx : X.Coprime n) (k : ℕ) :
    ((ZMod.unitOfCoprime X hx ^ k : (ZMod n)ˣ) : ZMod n) = ↑(X^k) := by
  change Units.coeHom (ZMod n) (ZMod.unitOfCoprime X hx ^ k) = _
  rw [map_pow, Nat.cast_pow]
  rfl

/-- Removing the common odd or binary part of the exponent by the
order of a quotient in the unit group. -/
theorem reduce_to_square {p b A B k : ℕ} (hp : p.Prime) (op : Odd p)
    (hAB : B < A) (ha : ¬ p ∣ A) (hb : ¬ p ∣ B)
    (hcop : Nat.Coprime k (p^(b-1) * ((p-1)/2)))
    (h : p^b ∣ A^(2*k) - B^(2*k)) : p^b ∣ A^2 - B^2 := by
  by_cases hz : b=0
  · simp [hz]
  letI : NeZero (p^b) := ⟨pow_ne_zero b hp.ne_zero⟩
  have hu : A.Coprime (p^b) := hp.coprime_pow_of_not_dvd ha
  have hv : B.Coprime (p^b) := hp.coprime_pow_of_not_dvd hb
  let U := ZMod.unitOfCoprime A hu
  let V := ZMod.unitOfCoprime B hv
  have he : U^(2*k) = V^(2*k) := by
    apply Units.ext
    unfold U V
    rw [unit_pow hu, unit_pow hv, ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hAB.le _)).mpr h).symm
  have ho : orderOf (U/V) ∣ 2*k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [div_pow, he, div_self']
  have ht : orderOf (U/V) ∣ 2*(p^(b-1)*((p-1)/2)) := by
    have hor : orderOf (U/V) ∣ Fintype.card (ZMod (p^b))ˣ := orderOf_dvd_card
    have oddp := Nat.odd_iff.mp op
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega : 0 < b)] at hor
    rw [mul_left_comm, show 2*((p-1)/2) = p-1 by omega]
    exact hor
  have hd := Nat.dvd_gcd ho ht
  rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hd
  have hh := orderOf_dvd_iff_pow_eq_one.mp hd
  rw [div_pow, div_eq_one] at hh
  have hh' := congrArg (fun z : (ZMod (p^b))ˣ => (z : ZMod (p^b))) hh
  dsimp only [U,V] at hh'
  rw [unit_pow hu, unit_pow hv, ZMod.natCast_eq_natCast_iff] at hh'
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hAB.le 2)).mp hh'.symm

theorem separation_sixteen {p b A B : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (oA : Odd A) (oB : Odd B) (hAB : B < A) (ha : ¬ p ∣ A) (hb : ¬ p ∣ B)
    (h : p^b ∣ A^16 - B^16) : p^b < A := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have hc : Nat.Coprime 2 (p^(b-1)*((p-1)/2)) :=
    Nat.coprime_two_left.mpr (op.pow.mul (Nat.odd_iff.mpr (by omega)))
  exact separation_two hp op oA oB hAB ha
    (reduce_to_square (k:=8) hp op hAB ha hb (hc.pow_left 3) h)

theorem separation_fourteen {p b A B : ℕ} (hp : p.Prime) (op : Odd p)
    (hp7 : p ≠ 7) (h7 : ¬ 7 ∣ p-1)
    (oA : Odd A) (oB : Odd B) (hAB : B < A) (ha : ¬ p ∣ A) (hb : ¬ p ∣ B)
    (h : p^b ∣ A^14 - B^14) : p^b < A := by
  have pr : Nat.Prime 7 := by decide
  have hcp : Nat.Coprime 7 p := pr.coprime_iff_not_dvd.mpr (by
    intro hh
    have := (Nat.dvd_prime hp).mp hh
    omega)
  have hch : Nat.Coprime 7 ((p-1)/2) := pr.coprime_iff_not_dvd.mpr (by
    intro hh
    have := Nat.odd_iff.mp op
    omega)
  exact separation_two hp op oA oB hAB ha
    (reduce_to_square (k:=7) hp op hAB ha hb ((hcp.pow_right _).mul_right hch) h)

#print axioms square_factor
#print axioms separation_two
#print axioms reduce_to_square
#print axioms separation_sixteen
#print axioms separation_fourteen

end Range850.Power

namespace Range850.High
open Range850.Power
structure Row where
  b : ℕ
  d : ℕ
  u : ℕ
  c : ℕ
  t : ℕ
deriving DecidableEq

def tailRows : List Row :=
  [⟨2,3,5,4,1⟩, ⟨2,3,13,4,1⟩, ⟨2,3,21,4,1⟩,
   ⟨2,3,29,4,1⟩, ⟨2,3,33,7,1⟩, ⟨2,3,37,4,1⟩,
   ⟨2,3,45,4,1⟩, ⟨2,3,53,4,1⟩, ⟨2,3,61,4,1⟩,
   ⟨2,3,69,4,1⟩, ⟨2,7,65,8,1⟩, ⟨4,5,17,6,1⟩,
   ⟨4,5,33,8,2⟩, ⟨4,5,49,6,1⟩]

def dataOK (z : Row) (v : ℕ) : Bool := decide (
  v%2 = 1 ∧ z.b*z.u ≤ 37*z.d ∧ (z.d-z.b)*z.u ≤ 38*z.d ∧
  (z.c=4 → v=5) ∧
  ((2^z.c*v+1) * 3^(z.t*(z.u-1))) % (2^(z.c+3)) = 1)

def short (z : Row) (n : ℕ) : Bool := decide (
  n ∣ z.u-1 ∧ (10*z.b+1)*z.u+380*z.d < 10*n*z.b*z.u)

def good (z : Row) (v : ℕ) : Bool :=
  !dataOK z v || ((z == ⟨2,3,29,4,1⟩ && short z 14) ||
    (v%4 == 3 && short z 16))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem finite_check : tailRows.all (fun z => (List.range 8).all (good z)) = true := by
  decide +kernel

theorem last_cases {z : Row} {p : ℕ} (h : z ∈ tailRows)
    (hd : dataOK z (p%8) = true) :
    (z = ⟨2,3,29,4,1⟩ ∧ short z 14 = true) ∨ (p%4=3 ∧ short z 16 = true) := by
  have ha := List.all_eq_true.mp finite_check z h
  have hc := List.all_eq_true.mp ha (p%8) (List.mem_range.mpr (by omega))
  simp [good, hd] at hc
  rcases hc with h1|⟨h2,h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨by omega,h3⟩

def roots (p b n : ℕ) : Prop :=
  ∃ A B : ℕ, Odd A ∧ Odd B ∧ B < A ∧ ¬ p ∣ A ∧ ¬ p ∣ B ∧
    p^b ∣ A^n - B^n ∧ A ≤ p^b

theorem last_exclusion {z : Row} {p : ℕ} (hp : p.Prime) (op : Odd p)
    (hp7 : p ≠ 7) (h : z ∈ tailRows) (hd : dataOK z (p%8) = true)
    (local7 : z = ⟨2,3,29,4,1⟩ → ¬ 7 ∣ p-1)
    (lift : ∀ n : ℕ, n=14 ∨ n=16 → short z n = true → roots p z.b n) :
    False := by
  rcases last_cases h hd with ⟨hz,hs⟩|⟨hv,hs⟩
  · obtain ⟨A,B,hA,hB,lt,ha,hb,hpow,hbound⟩ := lift 14 (.inl rfl) hs
    exact (Nat.not_lt_of_ge hbound)
      (separation_fourteen hp op hp7 (local7 hz) hA hB lt ha hb hpow)
  · obtain ⟨A,B,hA,hB,lt,ha,hb,hpow,hbound⟩ := lift 16 (.inr rfl) hs
    exact (Nat.not_lt_of_ge hbound)
      (separation_sixteen hp hv hA hB lt ha hb hpow)

#print axioms finite_check
#print axioms last_cases
#print axioms last_exclusion
end Range850.High
