import Mathlib.Tactic
namespace Stage72
set_option maxHeartbeats 0

def eval72 : List Int → Int → Int
  | [],_ => 0
  | a::r,x => a+x*eval72 r x

def add72 : List Int → List Int → List Int
  | [],r => r
  | l,[] => l
  | a::l,b::r => (a+b)::add72 l r

def smul72 (a : Int) (l : List Int) : List Int := l.map (a*·)

def mul72 : List Int → List Int → List Int
  | [],_ => []
  | a::l,r => add72 (smul72 a r) (0::mul72 l r)

theorem evalAdd72 (l r : List Int) (x : Int) :
    eval72 (add72 l r) x=eval72 l x+eval72 r x := by
  induction l generalizing r with
  | nil => simp [eval72,add72]
  | cons a l ih =>
    cases r with
    | nil => simp [eval72,add72]
    | cons b r =>
      simp only [add72,eval72,ih]
      ring

theorem evalSmul72 (a : Int) (l : List Int) (x : Int) :
    eval72 (smul72 a l) x=a*eval72 l x := by
  induction l with
  | nil => simp [smul72,eval72]
  | cons b l ih =>
    simp only [smul72,List.map_cons,eval72] at ih ⊢
    rw [ih]
    ring

theorem evalMul72 (l r : List Int) (x : Int) :
    eval72 (mul72 l r) x=eval72 l x*eval72 r x := by
  induction l with
  | nil => simp [mul72,eval72]
  | cons a l ih =>
    simp only [mul72,evalAdd72,evalSmul72,eval72,ih]
    ring

/-- Truncating at depth k preserves evaluation modulo x^k. -/
theorem takeCong72 (l : List Int) (k : Nat) (x : Int) :
    eval72 l x ≡ eval72 (l.take k) x [ZMOD x^k] := by
  induction k generalizing l with
  | zero => simp [Int.ModEq]
  | succ k ih =>
    cases l with
    | nil => simp [eval72]
    | cons a l =>
      simp only [List.take_succ_cons,eval72]
      rw [pow_succ']
      exact ((ih l).mul_left' (c:=x)).add_left a

def mulTrunc72 (k : Nat) (l r : List Int) := (mul72 l r).take k
def powTrunc72 (k : Nat) (l : List Int) : Nat → List Int
  | 0 => [1]
  | n+1 => mulTrunc72 k l (powTrunc72 k l n)

theorem mulTruncEval72 (k : Nat) (l r : List Int) (x : Int) :
    eval72 l x*eval72 r x ≡ eval72 (mulTrunc72 k l r) x [ZMOD x^k] := by
  rw [←evalMul72]
  exact takeCong72 _ _ _

theorem powTruncEval72 (k : Nat) (l : List Int) (n : Nat) (x : Int) :
    (eval72 l x)^n ≡ eval72 (powTrunc72 k l n) x [ZMOD x^k] := by
  induction n with
  | zero => simp [powTrunc72,eval72]
  | succ n ih =>
    rw [pow_succ']
    exact (ih.mul_left _).trans (mulTruncEval72 _ _ _ _)

#print axioms Stage72.powTruncEval72
end Stage72
