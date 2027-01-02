import Mathlib.Tactic
import Mathlib.GroupTheory.OrderOfElement

namespace ExternalFiveA1Jacobi

theorem high_factor_residues (A : ℕ) (h8 : A%8=0) (h3 : A%3=1) :
    (A+1)%8=1 ∧ (A+1)%12=5 := by omega

theorem odd_factor_residues (A : ℕ) (h : A%8=0) (hpos : 0<A) :
    (A-1)%8=7 ∧ (A+1)%8=1 := by omega

-- One side of the left pair has C-exponent even, the other odd;
-- the character bits therefore recover the C-character.
theorem character_parity : ∀ (c e d f u x y z eps : Fin 2),
    d.val=1 → f.val=0 →
    (c.val+e.val)%2=eps.val →
    (c.val*x.val+d.val*y.val)%2=(u.val*z.val+e.val*x.val+f.val*y.val)%2 →
    y.val=(u.val*z.val+eps.val*x.val)%2 := by decide

-- If 2^M has order four, the character equation fixes n modulo four.
theorem fourth_order_exponent {K : Type*} [Group K] (x : K) (n : ℕ)
    (hn : 1≤n) (ho : orderOf x=4) (hp : x^(n+1)=x^2) :
    n%4=1 := by
  have heq : n+1=(n-1)+2 := by omega
  rw [heq,pow_add] at hp
  have h1 : x^(n-1)=1 := by
    apply mul_right_cancel (b:=x^2)
    simpa using hp
  have hd := orderOf_dvd_of_pow_eq_one h1
  rw [ho] at hd
  omega

theorem resultant_shape {v w : ℕ} (h : v=4*w) (hw : w%4=1) :
    v%16=4 := by omega

theorem extra_prime_shape (k q ell : ℕ) (h1 : (k*q)%4=1)
    (h2 : (k*q*ell)%4=1) : ell%4=1 := by
  rw [Nat.mul_mod,h1] at h2
  simpa using h2

theorem a_mod4_forbidden_shape (a v : ℕ)
    (ha : a%4=1) (h : (v+a-1)%4=0) (hav : 1≤a) : v%4=0 := by omega

theorem r4_a_mod12 (a : ℕ) (h4 : a%4=1)
    (h3 : a%3≠0) (h3' : a%3≠1) : a%12=5 := by omega

theorem progression_classes : ∀ C : Fin 360,
    C.val%8=5 → C.val%9=1 → (C.val%5=2 ∨ C.val%5=3) →
    C.val=37 ∨ C.val=253 := by
  intro C h8 h9 h5
  have hx := C.isLt
  omega

theorem fixed_factors : (2:ℕ)^36-1=3^3*5*7*13*19*37*73*109 := by norm_num

-- The alternating geometric quotient evaluates to ell at -1.
theorem alternating_at_minus_one (n : ℕ) :
    ∑ j ∈ Finset.range n, ((-1:ℤ)^j)*(-1:ℤ)^j = n := by
  have hterm : ∀ j : ℕ, ((-1:ℤ)^j)*(-1:ℤ)^j=1 := by
    intro j
    rw [← mul_pow]
    norm_num
  simp [hterm]

#print axioms high_factor_residues
#print axioms odd_factor_residues
#print axioms character_parity
#print axioms fourth_order_exponent
#print axioms resultant_shape
#print axioms extra_prime_shape
#print axioms a_mod4_forbidden_shape
#print axioms r4_a_mod12
#print axioms progression_classes
#print axioms fixed_factors
#print axioms alternating_at_minus_one
end ExternalFiveA1Jacobi
