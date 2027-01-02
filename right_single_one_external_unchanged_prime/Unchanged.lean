import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightUnchanged

-- p-free factor size contradictions for eta>=3 and eta=1.
theorem cubic_dominates (r : ℤ) (hr:1<r) :
    (r-1)*(2*r-1)<2*r^3-1 := by
  have hrp : 0<r := by omega
  have hrm : 0<r-1 := by omega
  have hp : 0<2*r^2*(r-1) := by positivity
  nlinarith only [hp,hr]

theorem minus_eta_one (r S K : ℤ) (hr:0<r) (hS:1≤S) (hK:S+1≤K) :
    (r-1)*S<2*r*K-1 := by
  have hp := mul_nonneg (show 0≤2*r by omega) (show 0≤K-S-1 by omega)
  have hRS : 0<r*S := mul_pos hr (by omega)
  nlinarith only [hp,hRS,hr,hS]

theorem plus_eta_one (r S K : ℤ) (hr:0<r) (hS:3≤S) (hK:S-1≤K) :
    (r-1)*S<2*r*K+1 := by
  have hp := mul_nonneg (show 0≤2*r by omega) (show 0≤K-S+1 by omega)
  have hRS : 0<r*(S-2) := mul_pos hr (by omega)
  nlinarith only [hp,hRS,hS]

theorem plus_no_center (r K : ℤ) (hr:0<r) (hK:2≤K) :
    r-1<2*r*K+1 := by
  have hp := mul_nonneg (show 0≤r by omega) (show 0≤K-2 by omega)
  nlinarith only [hp,hr]

-- For mixed 3-left,5-center, the left parity is forced, including u.
theorem three_left_residue : ∀ C : Fin 8, ∀ c d : Fin 2,
    (C.val=1 ∨ C.val=3 ∨ C.val=7) →
    (3^c.val*C.val^d.val)%8=7 →
    C.val=7 ∧ c.val=0 ∧ d.val=1 := by decide

theorem three_left_mod5 : ∀ C : Fin 5, ∀ c d : Fin 4,
    c.val%2=0 → d.val%2=1 →
    (3^c.val*C.val^d.val)%5=2 →
    C.val=2 ∨ C.val=3 := by decide

theorem three_left_u_even : ∀ C : Fin 5, ∀ u e f : Fin 4,
    (C.val=2 ∨ C.val=3) → (e.val+f.val)%2=1 →
    (2^u.val*3^e.val*C.val^f.val)%5=2 →
    u.val%2=0 := by decide

theorem center_equal_five : ∀ S : Fin 8, ∀ i j k : Fin 2,
    (S.val=3 ∨ S.val=7) →
    (5^i.val*S.val^j.val)%8=7 →
    (5^i.val*S.val^k.val)%8=1 →
    S.val=7 ∧ i.val=0 ∧ j.val=1 ∧ k.val=0 := by decide

theorem exceptional_minus_parity : ∀ a b d : Fin 2,
    b.val=0 →
    (7^a.val*7^b.val*5^d.val)%8=7 →
    a.val=1 ∧ d.val=0 := by decide

theorem exceptional_plus_parity : ∀ p : Fin 8, ∀ e l : Fin 2,
    p.val%2=1 → e.val=1 →
    (3^e.val*p.val^l.val)%8=1 →
    p.val=3 ∧ l.val=1 := by decide

theorem exceptional_p_mod5 : ∀ p : Fin 5, ∀ e l : Fin 4,
    e.val%2=1 → l.val%2=1 →
    (3^e.val*p.val^l.val)%5=2 →
    p.val=1 ∨ p.val=4 := by decide

theorem exceptional_s_mod5 : ∀ S : Fin 5, ∀ k : Fin 4,
    k.val%2=1 → S.val^k.val%5=1 → S.val=1 := by decide

theorem exceptional_s_mod120 : ∀ S : Fin 120,
    S.val%8=7 → S.val%3=1 → S.val%5=1 → S.val=31 := by decide

-- Mixed 5-left,3-center: the left parity relation modulo 3.
theorem five_left_residues : ∀ C : Fin 8, ∀ c d : Fin 2,
    C.val%2=1 → (C.val^c.val*5^d.val)%8=7 →
    (C.val=3 ∧ c.val=1 ∧ d.val=1) ∨
    (C.val=7 ∧ c.val=1 ∧ d.val=0) := by decide

theorem five_left_mod3 : ∀ C : Fin 3, ∀ c d : Fin 2,
    c.val=1 → (C.val^c.val*5^d.val)%3=1 →
    C.val=2^d.val%3 := by decide

theorem five_left_u_parity : ∀ C : Fin 3, ∀ u d e f : Fin 2,
    e.val=1 → C.val=2^d.val%3 →
    (2^u.val*C.val^e.val*5^f.val)%3=1 →
    (u.val+d.val+f.val)%2=0 := by decide

theorem five_in_minus_C_not7 : ∀ a f b : Fin 2,
    f.val=1 → (7^a.val*5^f.val*7^b.val)%8≠7 := by decide

theorem five_in_minus_C3 : ∀ a f b : Fin 2,
    f.val=0 → (3^a.val*5^f.val*7^b.val)%8=7 →
    a.val=0 ∧ b.val=1 := by decide

#print axioms cubic_dominates
#print axioms minus_eta_one
#print axioms plus_eta_one
#print axioms plus_no_center
#print axioms three_left_residue
#print axioms three_left_mod5
#print axioms three_left_u_even
#print axioms center_equal_five
#print axioms exceptional_minus_parity
#print axioms exceptional_plus_parity
#print axioms exceptional_p_mod5
#print axioms exceptional_s_mod5
#print axioms exceptional_s_mod120
#print axioms five_left_residues
#print axioms five_left_mod3
#print axioms five_left_u_parity
#print axioms five_in_minus_C_not7
#print axioms five_in_minus_C3

end RightUnchanged
