import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightMixedQuartic

def trace6 : ℕ → ℤ
  | 0 => 1
  | 1 => 5
  | n+2 => 10*trace6 (n+1)-trace6 n

theorem trace6_pair (n : ℕ) :
    trace6 (2*n)%8=1 ∧ trace6 (2*n+1)%8=5 ∧
    trace6 (2*n)%5≠0 ∧ trace6 (2*n+1)%5=0 := by
  induction n with
  | zero => norm_num [trace6]
  | succ n ih =>
    rcases ih with ⟨h0,h1,h2,h3⟩
    have hA : trace6 (2*(n+1))=10*trace6 (2*n+1)-trace6 (2*n) := by
      rw[show 2*(n+1)=2*n+2 by omega]
      rfl
    have hB : trace6 (2*(n+1)+1)=10*trace6 (2*(n+1))-trace6 (2*n+1) := by
      calc
        trace6 (2*(n+1)+1) = trace6 ((2*n+1)+2) := by
          congr 1 <;> omega
        _ = 10*trace6 ((2*n+1)+1)-trace6 (2*n+1) := rfl
        _ = 10*trace6 (2*(n+1))-trace6 (2*n+1) := by
          rw[show (2*n+1)+1=2*(n+1) by omega]
    have ha8 : trace6 (2*(n+1))%8=1 := by omega
    have hb8 : trace6 (2*(n+1)+1)%8=5 := by omega
    have ha5 : trace6 (2*(n+1))%5≠0 := by omega
    have hb5 : trace6 (2*(n+1)+1)%5=0 := by omega
    exact ⟨ha8,hb8,ha5,hb5⟩

theorem trace6_div5 (n : ℕ) (h:trace6 n%5=0) : trace6 n%8=5 := by
  have hp := trace6_pair (n/2)
  by_cases hn:n%2=0
  · have hh:n=2*(n/2) := by omega
    rw[hh] at h
    exact False.elim (hp.2.2.1 h)
  · have hh:n=2*(n/2)+1 := by omega
    rw[hh]
    exact hp.2.1

theorem trace_squareclass : ∀ a b : Fin 2,
    (5^a.val*7^b.val)%8=5 → a.val=1 ∧ b.val=0 := by decide

theorem pell_from_halves (r V W : ℤ)
    (h1:r-1=3*V^2) (h2:2*r-1=W^2) :
    W^2-6*V^2=1 := by linear_combination 2*h1-h2

theorem quartic_from_pell (W A V : ℤ)
    (h1:W^2-6*V^2=1) (hW:W=5*A^2) :
    25*A^4-6*V^2=1 := by
  rw[hW] at h1
  linear_combination h1

theorem explicit_solution : (25:ℤ)*1^4-6*2^2=1 := by decide

-- The external Bennett--Walsh uniqueness statement is an explicit hypothesis,
-- not asserted as a Lean axiom. The transfer to the rank-six contradiction
-- is fully checked.
theorem transfer_unique (r W A V : ℤ)
    (hr:61≤r) (ha:0<A) (hv:0<V)
    (h1:r-1=3*V^2) (h2:2*r-1=W^2) (hW:W=5*A^2)
    (unique:∀ a v:ℤ,0<a → 0<v → 25*a^4-6*v^2=1 → a=1 ∧ v=2) :
    False := by
  have hq := quartic_from_pell W A V (pell_from_halves r V W h1 h2) hW
  obtain ⟨ha1,hv2⟩ := unique A V ha hv hq
  rw[ha1] at hW
  norm_num at hW
  rw[hW] at h2
  norm_num at h2
  omega

#print axioms trace6_pair
#print axioms trace6_div5
#print axioms trace_squareclass
#print axioms pell_from_halves
#print axioms quartic_from_pell
#print axioms explicit_solution
#print axioms transfer_unique

end RightMixedQuartic
