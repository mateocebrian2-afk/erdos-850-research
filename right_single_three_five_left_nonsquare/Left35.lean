import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightThreeFiveLeft

def trace3 : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | n+2 => 4*trace3 (n+1)-trace3 n

def trace15 : ℕ → ℤ
  | 0 => 1
  | 1 => 4
  | n+2 => 8*trace15 (n+1)-trace15 n

theorem trace3_pair (n : ℕ) :
    trace3 (2*n)%2=1 ∧ trace3 (2*n+1)%4=2 := by
  induction n with
  | zero => norm_num [trace3]
  | succ n ih =>
    rcases ih with ⟨h0,h1⟩
    have hA : trace3 (2*(n+1))=4*trace3 (2*n+1)-trace3 (2*n) := by
      rw[show 2*(n+1)=2*n+2 by omega]
      rfl
    have hB : trace3 (2*(n+1)+1)=4*trace3 (2*(n+1))-trace3 (2*n+1) := by
      calc
        trace3 (2*(n+1)+1) = trace3 ((2*n+1)+2) := by congr 1 <;> omega
        _ = 4*trace3 ((2*n+1)+1)-trace3 (2*n+1) := rfl
        _ = 4*trace3 (2*(n+1))-trace3 (2*n+1) := by
          rw[show (2*n+1)+1=2*(n+1) by omega]
    constructor <;> omega

theorem trace15_pair (n : ℕ) :
    trace15 (2*n)%2=1 ∧ trace15 (2*n+1)%8=4 := by
  induction n with
  | zero => norm_num [trace15]
  | succ n ih =>
    rcases ih with ⟨h0,h1⟩
    have hA : trace15 (2*(n+1))=8*trace15 (2*n+1)-trace15 (2*n) := by
      rw[show 2*(n+1)=2*n+2 by omega]
      rfl
    have hB : trace15 (2*(n+1)+1)=8*trace15 (2*(n+1))-trace15 (2*n+1) := by
      calc
        trace15 (2*(n+1)+1) = trace15 ((2*n+1)+2) := by congr 1 <;> omega
        _ = 8*trace15 ((2*n+1)+1)-trace15 (2*n+1) := rfl
        _ = 8*trace15 (2*(n+1))-trace15 (2*n+1) := by
          rw[show (2*n+1)+1=2*(n+1) by omega]
    constructor <;> omega

theorem no_trace3_div5 : ∀ U : Fin 5,
    (5-(3*U.val^2)%5)%5≠1 := by decide

theorem pell_double_trace (T U D : ℤ)
    (h:T^2-D*U^2=1) :
    T^2+D*U^2=2*T^2-1 ∧ T*U+U*T=2*T*U := by
  constructor
  · linear_combination -h
  · ring

theorem pell6_quartic (T A U : ℤ) (h:T^2-6*U^2=1) (hT:T=5*A^2) :
    25*A^4-6*U^2=1 := by
  rw[hT] at h
  linear_combination h

theorem finite_pell_exceptions :
    (2*5^2-1:ℕ)=49 ∧ 49^2=7^4 ∧
    (2*2^2-1:ℕ)=7 ∧ (7^2+1)/2=25 ∧
    (2*4^2-1:ℕ)=31 ∧ (31^2+1)/2=13*37 := by decide

-- Abstract signs: 0 is positive character, 1 is negative.
theorem one_center_one7 : ∀ a b i j k h : Fin 2,
    i.val=1 → k.val=0 → h.val=1 →
    (a.val*i.val+b.val*j.val)%2=0 →
    (a.val*k.val+b.val*h.val)%2=0 →
    a.val=0 ∧ b.val=0 := by decide

theorem both_center7 : ∀ a b i j : Fin 2,
    (i.val+j.val)%2=1 →
    (a.val*i.val+b.val*j.val)%2=0 →
    (a.val+b.val)%2=0 →
    a.val=0 ∧ b.val=0 := by decide

theorem minus_three_even : ∀ a b : Fin 2,
    (3^a.val*7^b.val)%8=7 → a.val=0 ∧ b.val=1 := by decide

theorem minus_three_w2 : ∀ a b : Fin 2,
    (3^a.val*7^b.val)%8=3 → a.val=1 ∧ b.val=0 := by decide

theorem w2_mod9 : ∀ a eta U : Fin 3,
    a.val=(2*eta.val+1)%3 →
    (6+6*((a.val*U.val)%3))%9=6 →
    (3+6*((eta.val*U.val)%3))%9=0 →
    (U.val=1 ∨ U.val=2) → U.val=1 := by decide

theorem minus_35_parity : ∀ a g b : Fin 2,
    (3^a.val*5^g.val*7^b.val)%8=7 → a.val=g.val := by decide

theorem surplus_three_parity_impossible : ∀ u f : Fin 2,
    u.val=f.val → (u.val+f.val)%2=1 → False := by decide

theorem surplus_five_u_even : ∀ u : Fin 2,
    (3+3-(2^u.val%3))%3=2 → u.val=0 := by decide

theorem plus_residue5 : ∀ a : Fin 2,
    (5^a.val)%8=1 → a.val=0 := by decide

theorem plus_mod3 : ∀ a : Fin 2,
    (5^a.val)%3=2 → a.val=1 := by decide

#print axioms trace3_pair
#print axioms trace15_pair
#print axioms no_trace3_div5
#print axioms pell_double_trace
#print axioms pell6_quartic
#print axioms finite_pell_exceptions
#print axioms one_center_one7
#print axioms both_center7
#print axioms minus_three_even
#print axioms minus_three_w2
#print axioms w2_mod9
#print axioms minus_35_parity
#print axioms surplus_three_parity_impossible
#print axioms surplus_five_u_even
#print axioms plus_residue5
#print axioms plus_mod3

end RightThreeFiveLeft
