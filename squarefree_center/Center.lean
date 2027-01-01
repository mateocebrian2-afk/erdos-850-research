import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace SquarefreeCenter

theorem small_multiple_zero (W Z k : ℤ)
    (hW : 0 < W) (hlo : -W < Z) (hhi : Z < W)
    (heq : Z = W*k) : Z = 0 := by
  by_cases hk : k = 0
  · simp [hk] at heq
    exact heq
  · by_cases hp : 0 < k
    · have h : 0 ≤ W*(k-1) := mul_nonneg (le_of_lt hW) (by omega)
      nlinarith
    · have h : 0 ≤ W*(-k-1) := mul_nonneg (le_of_lt hW) (by omega)
      nlinarith

-- A = radical of the odd left part, B = radical of the odd right part.
-- T = remaining left multiplier. W = squarefree center before strict rise.
theorem signed_center_obstruction (A T B W : ℤ)
    (hA : 3 ≤ A) (hT : 1 ≤ T) (hB : 1 < B)
    (hW : W = 2*A*T+1) (hBnd : B ≤ A*T+1) (hne : B ≠ T)
    (hd : W ∣ 1+2*A*B ∨ W ∣ 1-2*A*B) : False := by
  have hp : 0 ≤ (A-3)*T := mul_nonneg (by omega) (by omega)
  have hpos : 0 < W := by nlinarith
  have hsum : T+B < W := by nlinarith
  rcases hd with hd | hd
  · obtain ⟨k, hk⟩ := hd
    have hh : T-B = W*(T*k-B) := by
      calc
        T-B = T*(1+2*A*B)-W*B := by rw [hW]; ring
        _ = W*(T*k-B) := by rw [hk]; ring
    have hzero := small_multiple_zero W (T-B) (T*k-B) hpos (by omega) (by omega) hh
    omega
  · obtain ⟨k, hk⟩ := hd
    have hh : T+B = W*(T*k+B) := by
      calc
        T+B = T*(1-2*A*B)+W*B := by rw [hW]; ring
        _ = W*(T*k+B) := by rw [hk]; ring
    have hzero := small_multiple_zero W (T+B) (T*k+B) hpos (by omega) (by omega) hh
    omega

def pw (p : Fin 8) (b : Bool) : Fin 8 := if b then p else 1

set_option maxHeartbeats 2000000 in
theorem two_center_residues : ∀ (p q : Fin 8) (a b c d : Bool),
    p.val % 2 = 1 → q.val % 2 = 1 →
    pw p a * pw q b = 7 → pw p c * pw q d = 1 →
    (a = true ∨ c = true) → (b = true ∨ d = true) →
    (c = true ∨ d = true) →
    ((p = 7 ∧ (q = 1 ∨ q = 7)) ∨ (q = 7 ∧ (p = 1 ∨ p = 7))) := by decide

theorem crossed_center_parities : ∀ (a b c d : Bool),
    pw 7 a * pw 1 b = 7 → pw 7 c * pw 1 d = 1 →
    a = true ∧ c = false := by decide

def pw4 (p : Fin 4) (b : Bool) : Fin 4 := if b then p else 1

theorem right_prime_class : ∀ (p : Fin 4) (a b c d : Bool),
    p.val % 2 = 1 →
    pw4 3 a * pw4 p b = 1 → pw4 3 c * pw4 p d = 1 →
    (a = true ∨ c = true) → p = 3 := by decide

theorem split_identity (U V : ℤ) : U*U-V*V = (U-V)*(U+V) := by ring


-- Cubic exponent gives 3*C = r^2-r+1 with both odd primes 3 mod 4.
theorem cubic_mod_four (r C : ℤ) (hr : r % 4 = 3) (hC : C % 4 = 3)
    (heq : r*r-r+1 = 3*C) : False := by
  let k := r / 4
  let j := C / 4
  have hr' : r = 4*k+3 := by dsimp [k]; omega
  have hC' : C = 4*j+3 := by dsimp [j]; omega
  rw [hr', hC'] at heq
  have hd : (4 : ℤ) ∣ 2 := by
    refine ⟨4*k*k+5*k-3*j, ?_⟩
    nlinarith
  norm_num at hd

#print axioms cubic_mod_four
#print axioms small_multiple_zero
#print axioms signed_center_obstruction
#print axioms two_center_residues
#print axioms crossed_center_parities
#print axioms right_prime_class
#print axioms split_identity

end SquarefreeCenter
