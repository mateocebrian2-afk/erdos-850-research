import Mathlib.Tactic
namespace SymbolicRankSix850

def transfer2 (a u : Nat) : Nat :=
  (a%2+(a/2)*(u%2))%2 + 2*((a/2)*(u/2)%2)

def transfer3 (a u : Nat) : Nat :=
  (a%2+(a/4)*(u%2))%2 + 2*((a/2%2+(a/4)*(u/2%2))%2) +
    4*((a/4)*(u/4)%2)

theorem left_unique :
    ∀ u a b : Fin 4, transfer2 a.val u.val = 2 →
      transfer2 b.val u.val = 2 → a = b := by decide

theorem right_unique :
    ∀ u a b : Fin 4, transfer2 a.val u.val = 3 →
      transfer2 b.val u.val = 3 → a = b := by decide

theorem center_unique :
    ∀ u a b : Fin 8, transfer3 a.val u.val = 5 →
      transfer3 b.val u.val = 5 → a = b := by decide

theorem left_odd_signature :
    ∀ u a : Fin 4, transfer2 a.val u.val = 2 → u.val/2=1 := by decide

theorem center_odd_signature :
    ∀ u a : Fin 8, transfer3 a.val u.val = 5 → u.val/4=1 := by decide

theorem right_odd_signature :
    ∀ u a : Fin 4, transfer2 a.val u.val = 3 → u.val/2=1 := by decide

-- The parity atlas gives a single transformed pattern, even when the
-- actual generator signatures are not the reference signatures.
theorem equal_actual_parities (u w a a' c c' : Fin 4) (v b b' : Fin 8)
    (h1 : transfer2 a.val u.val=2) (h2 : transfer2 a'.val u.val=2)
    (h3 : transfer3 b.val v.val=5) (h4 : transfer3 b'.val v.val=5)
    (h5 : transfer2 c.val w.val=3) (h6 : transfer2 c'.val w.val=3) :
    a=a' ∧ b=b' ∧ c=c' :=
  ⟨left_unique u a a' h1 h2, center_unique v b b' h3 h4,
    right_unique w c c' h5 h6⟩

-- Bookkeeping for products: parity of the transformed exponent is
-- governed only by the two input parities.
theorem parity_transfer (a b k : Nat) :
    (a+b*k)%2 = (a%2+(b%2)*(k%2))%2 := by
  rw [Nat.add_mod, Nat.mul_mod]
  simp [Nat.add_mod, Nat.mul_mod]

-- External Størmer squareclass separation is an explicit hypothesis:
-- same support and all equal exponent parities imply equal centers.
theorem close_family (N M : Nat) (u w a a' c c' : Fin 4) (v b b' : Fin 8)
    (stormer : a=a' → b=b' → c=c' → N=M)
    (h1 : transfer2 a.val u.val=2) (h2 : transfer2 a'.val u.val=2)
    (h3 : transfer3 b.val v.val=5) (h4 : transfer3 b'.val v.val=5)
    (h5 : transfer2 c.val w.val=3) (h6 : transfer2 c'.val w.val=3) : N=M := by
  obtain ⟨ha,hb,hc⟩ := equal_actual_parities u w a a' c c' v b b' h1 h2 h3 h4 h5 h6
  exact stormer ha hb hc

#print axioms left_unique
#print axioms right_unique
#print axioms center_unique
#print axioms left_odd_signature
#print axioms center_odd_signature
#print axioms right_odd_signature
#print axioms equal_actual_parities
#print axioms parity_transfer
#print axioms close_family
end SymbolicRankSix850
