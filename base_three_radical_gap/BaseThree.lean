import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace BaseThreeRadicalGap

theorem exceptional_even_5 : Nat.gcd (2*3^5+1) (3*2^9+1) = 1 := by decide
theorem exceptional_even_9 : Nat.gcd (2*3^9+1) (3*2^17+1) = 1 := by decide
theorem exceptional_even_17 : Nat.gcd (2*3^17+1) (3*2^33+1) = 1 := by decide

theorem same_right_residue : ∀ B C : Fin 8,
    B.val % 2 = 1 → C.val % 2 = 1 → B*C = 1 → B=C := by decide

def bitPow (r : Fin 8) (b : Bool) : Fin 8 := if b then r else 1

theorem quotient_five : ∀ (B : Fin 8) (b : Bool),
    bitPow B b = 5 → b = true ∧ B = 5 := by decide

theorem factor_pattern_residues :
    ((5 : Fin 8) * 7 = 3) ∧ ((5 : Fin 8) * 5 = 1) ∧
    ((7 : Fin 8) * 1 = 7) ∧ ((5 : Fin 8) * 1 = 5) := by decide

-- w represents s^(2k-1); the conclusion is s^(2k+1) = square + 6.
theorem square_plus_six (R U s t P w : ℤ)
    (ht : t=U+R)
    (hX : s*t=6*R^2+1)
    (hgap : P*s=U-R)
    (hc : w-1=6*P) :
    s*s*w=(6*R-s)^2+6 := by
  have hw : s*w=s+6*(U-R) := by
    nlinarith [congrArg (fun x : ℤ => s*x) hc]
  have hw2 := congrArg (fun x : ℤ => s*x) hw
  have hx2 : s*(U+R)=6*R^2+1 := by simpa [ht] using hX
  nlinarith

-- Odd-u right endpoint relation, Z=C^(d-1), W=B^(e-1), S=st.
theorem crossed_right (R V B C Z W S : ℤ)
    (hX : 3*R^2+1=4*B*C*Z)
    (hY : 6*V^2+1=B*C*W)
    (hgap : R^2-2*V^2=B*C*S)
    (hB : B≠0) (hC : C≠0) :
    3*S=4*Z-W := by
  have hp : B*C*(3*S-4*Z+W)=0 := by nlinarith
  have hz : 3*S-4*Z+W=0 := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hB hC)
  omega

-- T=t^(j-1), E=B^(e-1), D=C^(d-2).
theorem odd_right_congruence (B C s t E D T : ℤ)
    (hEq : 3*s*t=4*C*D-E)
    (hY : s*t*T=2*B*C*E-1) :
    C ∣ E*T-3 := by
  refine ⟨4*D*T-6*B*E, ?_⟩
  nlinarith [congrArg (fun x : ℤ => x*T) hEq]

theorem residue_seven_mod_twelve (C : ℤ)
    (h8 : C%8=7) (h3 : C%3=1) : C%12=7 := by omega

-- The parity table used to identify the odd-u center chart.
theorem odd_center_table : ∀ a b c d : Bool,
    bitPow 7 a * bitPow 7 b = 7 →
    bitPow 7 c * bitPow 7 d = 1 →
    (a=true ∨ c=true) → (b=true ∨ d=true) →
    c=true ∧ d=true := by decide

#print axioms exceptional_even_5
#print axioms exceptional_even_9
#print axioms exceptional_even_17
#print axioms same_right_residue
#print axioms quotient_five
#print axioms factor_pattern_residues
#print axioms square_plus_six
#print axioms crossed_right
#print axioms odd_right_congruence
#print axioms residue_seven_mod_twelve
#print axioms odd_center_table

end BaseThreeRadicalGap
