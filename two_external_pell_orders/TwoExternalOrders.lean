import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace TwoExternalPellOrders

-- Exact transfer to a single plus-form Pell equation, after
-- absorbing the common square from the right coordinates.
theorem left_plus_normalization (C A U r B Z L : ℤ)
    (hZ:Z=r*B^2) (hdiv:Z=B*L)
    (h1:C*A^2-Z=1) (h2:C*U^2-r*Z^2=1) :
    C*A^2-Z=1 ∧ C*U^2-Z*L^2=1 := by
  constructor
  · exact h1
  · have hh:r*Z^2=Z*L^2 := by
      calc
        r*Z^2 = r*(B*L)^2 := by rw[←hdiv]
        _ = (r*B^2)*L^2 := by ring
        _ = Z*L^2 := by rw[←hZ]
    linarith

theorem left_parity_pell (C A U r B Z L : ℤ)
    (hZ:Z=r*B^2) (hdiv:Z=B*L) (h1:C*A^2-Z=1)
    (h2:C*U^2-r*Z^2=1) (he:L%2=0) (hLp:0<L)
    (descent:∀ x y:ℤ,0<x→x%2=0→C*y^2-Z*x^2=1→False) : False := by
  exact descent L U hLp he (left_plus_normalization C A U r B Z L hZ hdiv h1 h2).2

-- Center quotient at odd exponent d and one power of two in A.
theorem geometric_first_terms : ∀ A : Fin 8,
    A.val=6 → (A.val^2+8-A.val+1)%8=7 := by decide

theorem uplus1_not_seven (u:ℕ) (h:4∣u) : (u+1)%8≠7 := by
  obtain ⟨k,hk⟩ := h
  omega

theorem center_overlap_even_base : ∀ z h : Fin 2,
    h.val=(z.val+1)%2 → h.val=1 → z.val=0 := by decide

-- New Q=5 modulo8 cases absent from the g=2 proof of PR 233.
theorem Q5_parity : ∀ P : Fin 8, ∀ e d f : Fin 2,
    P.val%2=1 → (P.val^e.val*5^d.val)%8=7 →
    (d.val+f.val)%2=1 →
    (P.val=3 ∧ e.val=1 ∧ d.val=1 ∧ f.val=0) ∨
    (P.val=7 ∧ e.val=1 ∧ d.val=0 ∧ f.val=1) := by decide

theorem Q_even_cannot_minus : ∀ Q : Fin 15, ∀ a f : Fin 4,
    Q.val%3≠0 → Q.val%5≠0 →
    f.val%2=0 →
    (2^a.val*Q.val^f.val)%3=2 →
    (2^a.val*Q.val^f.val)%5=4 → False := by decide

theorem Q_even_plus_mu_even : ∀ Q : Fin 5, ∀ mu f : Fin 4,
    Q.val≠0 → f.val%2=0 →
    (2^mu.val*Q.val^f.val)%5=1 →
    mu.val%2=0 := by decide

theorem P3_low_mod16 : ∀ P : Fin 16, ∀ e : Fin 4,
    P.val%8=3 → e.val%2=1 →
    (2*P.val^e.val+2)%16=8 := by decide

theorem P7_low_mod16 : ∀ P : Fin 16, ∀ e : Fin 4,
    P.val%8=7 → e.val%2=1 →
    (2*P.val^e.val+14)%16=12 := by decide

theorem Q5_high_mod16 : ∀ Q : Fin 16, ∀ f : Fin 4,
    Q.val%8=5 → f.val%2=1 → (4*Q.val^f.val)%16=4 := by decide

theorem Q5_low_mod16 : ∀ Q : Fin 16, ∀ f : Fin 4,
    Q.val%8=5 → f.val%2=1 →
    (2*Q.val^f.val+2)%16=12 ∧ (2*Q.val^f.val+15)%8=1 := by decide

theorem Q_low_mod5_impossible : ∀ Q : Fin 5, ∀ n f : Fin 4,
    n.val%2=1 → f.val%2=1 → Q.val^n.val%5=4 →
    (2*Q.val^f.val)%5≠4 := by decide

theorem pure2_exceptions :
    ((15^2+1)/2:ℕ)=113 ∧ 113-1=16*7 ∧
    ((225^2+1)/2:ℕ)=17*1489 := by decide

-- Base-factor size bounds for arbitrary g in the all-changing case.
theorem eta_at_least_two (r:ℤ) (hr:1<r) :
    (r-1)*(2*r-1)<2*r^2-1 := by
  nlinarith only [hr]

theorem square_factor_large (r Z:ℤ) (hr:1<r) (hZ:2*r≤Z) :
    (r-1)*(2*r-1)<Z^2+1 := by
  have hp := mul_nonneg (show 0≤Z-2*r by omega) (show 0≤Z+2*r by omega)
  have hp2 : 0≤r^2 := by positivity
  nlinarith only [hp,hp2,hr]

theorem odd_quotient_large (r Z:ℤ) (hr:1<r) (hZ:2*r≤Z) :
    (r-1)*(2*r-1)<Z^2-Z+1 := by
  have hp := mul_nonneg (show 0≤Z-2*r by omega) (show 0≤Z+2*r-1 by omega)
  have hp2 : 0≤r^2 := by positivity
  nlinarith only [hp,hp2,hr]

theorem minus_eta_one (r S K:ℤ) (hr:1<r) (hS:1≤S) (hK:S+1≤K) :
    (r-1)*S<2*r*K-1 := by
  have hp := mul_nonneg (show 0≤2*r by omega) (show 0≤K-S-1 by omega)
  have hRS : 0<r*S := mul_pos (by omega) (by omega)
  nlinarith only [hp,hRS,hr,hS]

theorem plus_eta_one (r S K:ℤ) (hr:1<r) (hS:3≤S) (hK:S-1≤K) :
    (r-1)*S<2*r*K+1 := by
  have hp := mul_nonneg (show 0≤2*r by omega) (show 0≤K-S+1 by omega)
  have hRS : 0<r*(S-2) := mul_pos (by omega) (by omega)
  nlinarith only [hp,hRS,hS]

-- If a common prime is unequal at its endpoints, the gap valuation
-- is their minimum, hence at most the smaller endpoint valuation.
theorem gap_at_most_Y (x y d:ℕ) (hne:x≠y) (h:d=min x y) : d≤y := by
  rw[h]
  exact min_le_right x y

-- Distinct external primes in disjoint base factors. A quotient
-- can overlap only at the odd prime ell, so both quotients cannot
-- have external content if only these two are available.
theorem overlap_budget (p q ell:ℕ) (hpq:p≠q)
    (hminus:ell=p) (hplus:ell=q) : False := by omega

#print axioms left_plus_normalization
#print axioms left_parity_pell
#print axioms geometric_first_terms
#print axioms uplus1_not_seven
#print axioms center_overlap_even_base
#print axioms Q5_parity
#print axioms Q_even_cannot_minus
#print axioms Q_even_plus_mu_even
#print axioms P3_low_mod16
#print axioms P7_low_mod16
#print axioms Q5_high_mod16
#print axioms Q5_low_mod16
#print axioms Q_low_mod5_impossible
#print axioms pure2_exceptions
#print axioms eta_at_least_two
#print axioms square_factor_large
#print axioms odd_quotient_large
#print axioms minus_eta_one
#print axioms plus_eta_one
#print axioms gap_at_most_Y
#print axioms overlap_budget

end TwoExternalPellOrders
