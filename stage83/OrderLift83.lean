import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.BigOperators.Associated

namespace Stage83

private theorem dvdOrd83 (M E : ℕ) :
    M ∣ 3^E-1 ↔ orderOf (3:ZMod M) ∣ E := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ) ≤ 3)),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

/-- Every positive level of the p-adic tower, including the first six,
    has an exact test on the exponent. The test also covers E = 0. -/
theorem dvdLift83 {p T : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 0 < T)
    (ho : T = orderOf (3:ZMod p)) (hv : padicValNat p (3^T-1) = 6)
    (n : ℕ) (hn : 0 < n) (E : ℕ) :
    p^n ∣ 3^E-1 ↔ T*p^(n-6) ∣ E := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ 3^T-1 := (dvdOrd83 p T).mpr (ho ▸ dvd_refl _)
  have hscale (m : ℕ) : p^n ∣ 3^(T*m)-1 ↔ p^(n-6) ∣ m := by
    by_cases hm : m=0
    · simp [hm]
    have hgt := Nat.one_lt_pow ht.ne' (by decide : (1:ℕ) < 3)
    have hnt : ¬ p ∣ 3^T := fun h =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p) (hp.dvd_of_dvd_pow h)
    have hval := padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) hgt hd hnt hm
    rw [one_pow, ← pow_mul, hv] at hval
    rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt
        (Nat.one_lt_pow (mul_ne_zero ht.ne' hm) (by decide : (1:ℕ) < 3))),
        hval, padicValNat_dvd_iff_le hm]
    omega
  by_cases hm : T ∣ E
  · obtain ⟨m,rfl⟩ := hm
    rw [Nat.mul_dvd_mul_iff_left ht, hscale]
  · have hnot : ¬ p ∣ 3^E-1 := by rwa [dvdOrd83, ← ho]
    exact iff_of_false (fun h => hnot ((dvd_pow_self _ hn.ne').trans h))
      (fun h => hm (dvd_of_mul_right_dvd h))

theorem ordLift83 {p T : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 0 < T)
    (ho : T = orderOf (3:ZMod p)) (hv : padicValNat p (3^T-1) = 6)
    (n : ℕ) (hn : 0 < n) :
    orderOf (3:ZMod (p^n)) = T*p^(n-6) := by
  have H (E : ℕ) : orderOf (3:ZMod (p^n)) ∣ E ↔ T*p^(n-6) ∣ E :=
    (dvdOrd83 (p^n) E).symm.trans (dvdLift83 hp hp5 ht ho hv n hn E)
  exact Nat.dvd_antisymm ((H _).mpr dvd_rfl) ((H _).mp dvd_rfl)

open Polynomial

private theorem cycloProd83 {n : ℕ} (hn : 0 < n) :
    3^n-1 = ((cyclotomic n ℤ).eval 3).natAbs *
      ∏ d ∈ n.properDivisors, ((cyclotomic d ℤ).eval 3).natAbs := by
  have h := congrArg (eval (3:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  rw [← Nat.cons_self_properDivisors hn.ne', Finset.prod_cons, eval_mul, eval_prod,
    eval_sub, eval_pow, eval_X, eval_one] at h
  have he : ((3^n-1 : ℕ) : ℤ) = 3^n-1 := by
    rw [Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ) ≤ 3)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
  rw [← Int.natAbs_natCast (3^n-1), he, ← h, Int.natAbs_mul]
  congr 1
  generalize n.properDivisors = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

/-- All of the p-adic valuation lies in the cyclotomic factor at the exact order. -/
theorem cycloVal83 {p T : ℕ} (hp : p.Prime) (ht : 0 < T)
    (ho : T = orderOf (3:ZMod p)) :
    padicValNat p ((cyclotomic T ℤ).eval 3).natAbs = padicValNat p (3^T-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hcop : ¬ p ∣ ∏ d ∈ T.properDivisors, ((cyclotomic d ℤ).eval 3).natAbs := by
    apply hp.prime.not_dvd_finset_prod
    intro d hd hdiv
    have hpos := Nat.pos_of_mem_properDivisors hd
    have hg : p ∣ 3^d-1 := by
      rw [cycloProd83 hpos]
      exact dvd_mul_of_dvd_left hdiv _
    rw [dvdOrd83, ← ho] at hg
    exact (Nat.not_le_of_lt (Nat.mem_properDivisors.mp hd).2) (Nat.le_of_dvd hpos hg)
  have hne := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow ht.ne' (by decide : (1:ℕ)<3))
  rw [cycloProd83 ht, mul_ne_zero_iff] at hne
  rw [cycloProd83 ht, padicValNat.mul hne.1 hne.2,
    padicValNat.eq_zero_of_not_dvd hcop, add_zero]

theorem cycloLift83 {p T : ℕ} (hp : p.Prime) (ht : 0 < T)
    (ho : T = orderOf (3:ZMod p)) (hv : padicValNat p (3^T-1) = 6) :
    p^6 ∣ ((cyclotomic T ℤ).eval 3).natAbs ∧
      padicValNat p ((cyclotomic T ℤ).eval 3).natAbs = 6 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hval := (cycloVal83 hp ht ho).trans hv
  refine ⟨?_, hval⟩
  rw [← hval]
  exact pow_padicValNat_dvd

end Stage83

#print axioms Stage83.dvdLift83
#print axioms Stage83.ordLift83
#print axioms Stage83.cycloVal83
#print axioms Stage83.cycloLift83
