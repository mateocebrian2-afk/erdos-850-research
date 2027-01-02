import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ExternalFiveVariable

-- z=0 means C=5 mod 8, z=1 means C=7 mod 8.
-- t=0 means r=2 mod 5, t=1 means r=4 mod 5.
-- q=1 means C is a nonresidue mod 5. u,e,f encode parity.
theorem left_character_table : ∀ (z t q e f u : Fin 2),
    (1-z.val+q.val)%2=t.val →
    (e.val+z.val*f.val)%2=1 →
    (u.val+e.val+q.val*f.val)%2=t.val →
    ¬(u.val=0 ∧ f.val=1 ∧ e.val=1-z.val) →
    e.val=1 ∧ f.val=0 ∧ u.val=1-t.val := by
  intro z t q e f u
  fin_cases z <;> fin_cases t <;> fin_cases q <;> fin_cases e <;>
    fin_cases f <;> fin_cases u <;> decide

-- Odd residues are represented by 2*j+1, parity exponents by Fin 2.
theorem center_residue_table : ∀ (s t : Fin 4) (i j k l : Fin 2),
    ((2*s.val+1)^i.val*(2*t.val+1)^j.val)%8=7 →
    ((2*s.val+1)^k.val*(2*t.val+1)^l.val)%8=1 →
    (k.val=1 ∨ l.val=1) →
    ((s.val=3 ∧ (t.val=0 ∨ t.val=3)) ∨
     (t.val=3 ∧ (s.val=0 ∨ s.val=3))) := by
  intro s t i j k l
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    fin_cases k <;> fin_cases l <;> decide

-- For (s,t)=(7,1) modulo8, X exponent of s odd, Y exponent of s even
-- and Y exponent of t odd. Mod3 detects both primes individually.
theorem center_one_mod3 : ∀ (s t j : Fin 2),
    ((s.val+1)*(t.val+1)^j.val)%3=1 →
    (t.val+1)%3=1 → s.val=0 ∧ t.val=0 := by
  intro s t j
  fin_cases s <;> fin_cases t <;> fin_cases j <;> decide

-- For both primes 7 modulo8, Y exponents both odd and X exactly one odd.
theorem center_both_mod3 : ∀ (s t : Fin 2) (i j : Fin 2),
    i.val+j.val=1 →
    ((s.val+1)^i.val*(t.val+1)^j.val)%3=1 →
    ((s.val+1)*(t.val+1))%3=1 →
    s.val=0 ∧ t.val=0 := by
  intro s t i j
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;> decide

theorem three_mod16 : ∀ j : Fin 4, (3:ℕ)^j.val%16=3 → j.val=1 := by decide
theorem three_mod5 : (3:ℕ)^1%5=3 := by decide
theorem odd_two_four_mod5 : ∀ (r : Fin 5) (k : Fin 4),
    (r.val=2 ∨ r.val=4) → k.val%2=1 → r.val^k.val%5≠1 := by
  intro r k
  fin_cases r <;> fin_cases k <;> decide

-- Combining H bounds, when C | v implies log(C) < h.
theorem variable_cascade {H lc lr h : ℝ} (hh : 0 < h) (hlc : 0 < lc)
    (hr : lr < 400000000000*lc*h)
    (hH : H < 30000000000000*lc*lr*h)
    (hc : lc ≤ h) :
    H < 12000000000000000000000000*h^4 := by
  have hp : 0 < 30000000000000*lc*h := by positivity
  have h1 := mul_lt_mul_of_pos_right hr hp
  have h2 : lc^2 ≤ h^2 := by
    gcongr
  have h3 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (12000000000000000000000000:ℝ)*h^2 by positivity)
  nlinarith

theorem cutoff_fourth {H h y : ℝ} (hy : 1 ≤ y) (hh : 0 < h)
    (heq : H = (10:ℝ)^33*y^4)
    (hlog : h < 81+4*(y-1))
    (hH : H < 12000000000000000000000000*h^4) : False := by
  have hw : h ≤ 81*y := by linarith
  have hpow : h^4 ≤ (81*y)^4 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hpow
    (show (0:ℝ) ≤ 12000000000000000000000000 by norm_num)
  have hy4 : 0 < y^4 := by positivity
  norm_num at heq hm
  nlinarith

theorem small_constant : (2000000000000000000000000000:ℕ)*81^2 < 10^33 := by norm_num
theorem step1 : (200000000000000:ℕ)*264*81 < 10^19 := by norm_num
theorem step2 : (200000000000000:ℕ)*168*48 < 2*10^18 := by norm_num
theorem extra_step1 : (400000000000000:ℕ)*264*81 < 10^19 := by norm_num
theorem extra_step2 : (400000000000000:ℕ)*168*48 < 4*10^18 := by norm_num
theorem fourth_constant : (12000000000000000000000000:ℕ)*81^4 < 10^33 := by norm_num

#print axioms left_character_table
#print axioms center_residue_table
#print axioms center_one_mod3
#print axioms center_both_mod3
#print axioms three_mod16
#print axioms three_mod5
#print axioms odd_two_four_mod5
#print axioms variable_cascade
#print axioms cutoff_fourth
#print axioms small_constant
#print axioms step1
#print axioms step2
#print axioms extra_step1
#print axioms extra_step2
#print axioms fourth_constant
end ExternalFiveVariable
