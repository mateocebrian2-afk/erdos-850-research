import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace BaseThreeModularClosure

-- Nonzero powers can be reduced modulo p-1, for arbitrary exponents.
theorem cycle5 (b : Fin 5) (hb : b≠0) : b^4=1 := by revert b; decide
theorem cycle13 (b : Fin 13) (hb : b≠0) : b^12=1 := by revert b; decide

theorem pow_reduce5 (b : Fin 5) (hb : b≠0) (n : ℕ) : b^n=b^(n%4) := by
  calc
    b^n = b^(n%4+4*(n/4)) := by rw [Nat.mod_add_div]
    _ = b^(n%4) := by rw [pow_add,pow_mul,cycle5 b hb,one_pow,mul_one]

theorem pow_reduce13 (b : Fin 13) (hb : b≠0) (n : ℕ) : b^n=b^(n%12) := by
  calc
    b^n = b^(n%12+12*(n/12)) := by rw [Nat.mod_add_div]
    _ = b^(n%12) := by rw [pow_add,pow_mul,cycle13 b hb,one_pow,mul_one]

theorem mod5_nonzero_right : ∀ (B C : Fin 5) (e : Fin 4),
    B≠0 → C≠0 → B^e.val*C≠0 := by decide

theorem mod5_odd_exponent : ∀ n : Fin 4,
    n.val%2=1 → ((2:Fin 5)^n.val=2 ∨ (2:Fin 5)^n.val=3) := by decide

theorem mod5_center : ∀ (s t : Fin 5) (x j : Fin 4),
    x.val%2=0 → j.val%2=1 →
    s^x.val*t=2 → s*t^j.val=3 →
    (s*t=2 ∨ s*t=3) := by decide

theorem mod5_odd_right : ∀ (B C : Fin 5) (d : Fin 4),
    d.val%2=1 → B*C^d.val=1 → (B*C=1 ∨ B*C=4) := by decide

theorem mod5_product_contradiction : ∀ (q w : Fin 5),
    (q=1 ∨ q=4) → (w=2 ∨ w=3) → q*w≠4 := by decide

-- Modulo 7 uses only the equality of zero positions and the gap.
theorem mod7_nonzero_gap : ∀ Q W : Fin 7,
    Q≠0 → W≠0 → 3*Q*W+3*4≠5 := by decide

theorem mod7_orientation : ∀ A U Q W : Fin 7,
    (A=3 ∨ A=5) → (U=1 ∨ U=2 ∨ U=4) →
    (3*U+1=0 → A+1=0) →
    (6*U+1=0 → 2*A+1=0) → (2*A+1=0 → 6*U+1=0) →
    (Q=0 → A+1=0) → (W=0 → 2*A+1=0) →
    3*Q*W+3*U=A → A=3 ∧ U=1 := by
  intro A U Q W ha hu hr hc hc' hQ hW hg
  rcases ha with ha | ha
  · rw [ha] at hr hc hc' hQ hW hg ⊢
    rcases hu with hu | hu | hu
    · exact ⟨rfl,hu⟩
    · rw [hu] at hc'
      exact False.elim ((by decide : (6:Fin 7)*2+1≠0) (hc' (by decide)))
    · rw [hu] at hc'
      exact False.elim ((by decide : (6:Fin 7)*4+1≠0) (hc' (by decide)))
  · rw [ha] at hr hc hc' hQ hW hg ⊢
    rcases hu with hu | hu | hu
    · rw [hu] at hc
      exact False.elim ((by decide : (2:Fin 7)*5+1≠0) (hc (by decide)))
    · rw [hu] at hr
      exact False.elim ((by decide : (5:Fin 7)+1≠0) (hr (by decide)))
    · rw [hu] at hg
      have hqn : Q≠0 := fun h => (by decide : (5:Fin 7)+1≠0) (hQ h)
      have hwn : W≠0 := fun h => (by decide : (2:Fin 7)*5+1≠0) (hW h)
      exact False.elim (mod7_nonzero_gap Q W hqn hwn hg)

theorem no_a9 : (3:ℕ)^9+1=4*7*19*37 := by decide
theorem exponent_class_a (a : ℕ) (h8 : a%8=1) (h6 : a%6=1) : a%24=1 := by omega
theorem exponent_class_u (u : ℕ) (h4 : u%4=1) (h3 : u%3=0) : u%12=9 := by omega

def qr13 (r : Fin 13) : Bool :=
  if r=1 ∨ r=3 ∨ r=4 ∨ r=9 ∨ r=10 ∨ r=12 then true else false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mod13_right : ∀ (B C : Fin 13) (d e : Fin 12),
    d.val%2=0 → B*C^d.val=1 → B^e.val*C=3 → qr13 (B*C)=true := by
  intro B C d e
  fin_cases B <;> revert C d e <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mod13_center : ∀ (s t : Fin 13) (x j : Fin 12),
    x.val%2=0 → j.val%2=1 →
    s^x.val*t=7 → s*t^j.val=5 → qr13 (s*t)=false := by
  intro s t x j
  fin_cases s <;> revert t x j <;> decide

theorem mod13_product_contradiction : ∀ (q w : Fin 13),
    qr13 q=true → qr13 w=false → q*w≠9 := by decide

-- Compose the finite residue implications at their natural moduli.
theorem mod5_even_reduced (B C s t : Fin 5) (d x j : Fin 4)
    (hx : x.val%2=0) (hj : j.val%2=1)
    (hR : B*C^d.val=1) (hS : s^x.val*t=2)
    (hT : s*t^j.val=3) (hD : B*C*(s*t)=4) : d.val%2=0 := by
  by_contra hn
  have hd : d.val%2=1 := by omega
  exact mod5_product_contradiction (B*C) (s*t)
    (mod5_odd_right B C d hd hR) (mod5_center s t x j hx hj hS hT) hD

theorem mod13_impossible_reduced (B C s t : Fin 13) (d e x j : Fin 12)
    (hd : d.val%2=0) (hx : x.val%2=0) (hj : j.val%2=1)
    (hR : B*C^d.val=1) (hR' : B^e.val*C=3)
    (hS : s^x.val*t=7) (hS' : s*t^j.val=5)
    (hD : B*C*(s*t)=9) : False := by
  exact mod13_product_contradiction (B*C) (s*t)
    (mod13_right B C d e hd hR hR') (mod13_center s t x j hx hj hS hS') hD

#print axioms cycle5
#print axioms cycle13
#print axioms pow_reduce5
#print axioms pow_reduce13
#print axioms mod5_nonzero_right
#print axioms mod5_odd_exponent
#print axioms mod5_center
#print axioms mod5_odd_right
#print axioms mod5_product_contradiction
#print axioms mod7_nonzero_gap
#print axioms mod7_orientation
#print axioms no_a9
#print axioms exponent_class_a
#print axioms exponent_class_u
#print axioms mod13_right
#print axioms mod13_center
#print axioms mod13_product_contradiction
#print axioms mod5_even_reduced
#print axioms mod13_impossible_reduced

end BaseThreeModularClosure
