import PolyList72

namespace Stage75
open Stage72

/-- Exact truncated coefficient comparison, in ascending degree order.
The residual comparison allows trailing zeroes in just one list. -/
def residual75 (A B : List Int) (u k : Nat) : List Int :=
  add72 (mulTrunc72 k (powTrunc72 k [1,1] u) (mulTrunc72 k A A))
    (smul72 (-1) (mulTrunc72 k B B))

def cert75 (A B : List Int) (u k : Nat) : Bool :=
  (residual75 A B u k).all (fun z => z == 0)

theorem evalZero75 (l : List Int) (x : Int)
    (h : l.all (fun z => z == 0) = true) : eval72 l x = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [eval72, h.1, ih h.2]

/-- Every checked Padé certificate is valid at every integral argument. -/
theorem padeDiv75 (A B : List Int) (u k : Nat) (x : Int)
    (h : cert75 A B u k = true) :
    x^k ∣ (1+x)^u * (eval72 A x)^2 - (eval72 B x)^2 := by
  have H := evalZero75 (residual75 A B u k) x h
  simp only [residual75,evalAdd72,evalSmul72,neg_one_mul,←sub_eq_add_neg] at H
  have one := powTruncEval72 k [1,1] u x
  simp only [eval72,mul_zero,add_zero,mul_one] at one
  have ha := (one.mul (mulTruncEval72 k A A x)).trans (mulTruncEval72 k _ _ x)
  have he := ha.sub (mulTruncEval72 k B B x)
  rw [H,←sq,←sq] at he
  exact Int.modEq_zero_iff_dvd.mp he

end Stage75
#print axioms Stage75.padeDiv75
