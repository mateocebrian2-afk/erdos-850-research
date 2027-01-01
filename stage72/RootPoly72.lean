import PolyList72
import HalfTail70
namespace Stage72
open Finset Stage70
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def scale72 (m : Nat) : Nat := m^5*120

/-- Cleared coefficients of (1+x)^(-u/m) at depth six. -/
def coeff72 (m u j : Nat) : Nat :=
  m^(5-j)*(120/(j.factorial))*∏ i ∈ range j, (u+m*i)

def rootList72 (m u : Nat) : List Int :=
  (List.range 6).map (fun j => (-1:Int)^j*(coeff72 m u j:Int))

def rootTail72 (m u k : Nat) (x : Int) : Int :=
  ∑ j ∈ range k, (-1:Int)^j*(coeff72 m u j:Int)*x^j

theorem evalListRange72 (f : Nat→Int) (n : Nat) (x : Int) :
    eval72 ((List.range n).map f) x = ∑ j ∈ range n, f j*x^j := by
  induction n generalizing f with
  | zero => simp [eval72]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons,List.map_map,eval72,ih]
    rw [Finset.sum_range_succ']
    simp only [Function.comp_apply,pow_succ']
    rw [Finset.mul_sum]
    simp only [pow_zero,mul_one]
    rw [add_comm _ (f 0)]
    apply congrArg (fun z : Int => f 0+z)
    apply Finset.sum_congr rfl
    intro j hj
    ring

theorem rootEval72 (m u : Nat) (x : Int) :
    eval72 (rootList72 m u) x=rootTail72 m u 6 x := by
  unfold rootList72 rootTail72
  exact evalListRange72 _ _ _

/-- A small exact integer table: each product truncated at degree six
    is the constant M^m. No unverified polynomial identities are used. -/
theorem rootProduct72 (m u : Nat) (hm : 1≤m ∧ m≤27)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    mulTrunc72 6 (powTrunc72 6 [1,1] u) (powTrunc72 6 (rootList72 m u) m) =
      [(scale72 m:Int)^m,0,0,0,0,0] := by
  have Htab : ∀ (v : Fin 28) (w : Fin 16), (1≤v.val ∧ v.val≤27) →
      (3≤w.val ∧ w.val≤15 ∧ w.val%2=1) →
    mulTrunc72 6 (powTrunc72 6 [1,1] w.val) (powTrunc72 6 (rootList72 v.val w.val) v.val) =
      [(scale72 v.val:Int)^v.val,0,0,0,0,0] := by native_decide
  exact Htab ⟨m,by omega⟩ ⟨u,by have := hu.2.1; omega⟩ hm ⟨hu.1,hu.2.1,Nat.odd_iff.mp hu.2.2⟩

theorem rootIdentity72 (m u : Nat) (x : Int) (hm : 1≤m ∧ m≤27)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    x^6∣(1+x)^u*(rootTail72 m u 6 x)^m-(scale72 m:Int)^m := by
  have H1 := powTruncEval72 6 [1,1] u x
  have H2 := powTruncEval72 6 (rootList72 m u) m x
  have H3 := H1.mul H2
  have H4 := H3.trans (mulTruncEval72 6 (powTrunc72 6 [1,1] u) (powTrunc72 6 (rootList72 m u) m) x)
  rw [rootProduct72 m u hm hu,rootEval72] at H4
  simp only [eval72,mul_zero,add_zero,mul_one] at H4
  exact Int.modEq_iff_dvd.mp H4.symm

theorem coeffBound72 (m u j : Nat) (hm : 1≤m ∧ m≤27)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hj : j<6) :
    0<coeff72 m u j ∧ 2*coeff72 m u j<970000000000000 := by
  have Htab : ∀ (v : Fin 28) (w : Fin 16) (z : Fin 6), (1≤v.val ∧ v.val≤27) →
    (3≤w.val ∧ w.val≤15 ∧ w.val%2=1) →
    0<coeff72 v.val w.val z.val ∧ 2*coeff72 v.val w.val z.val<970000000000000 := by native_decide
  exact Htab ⟨m,by omega⟩ ⟨u,by have := hu.2.1; omega⟩ ⟨j,hj⟩ hm ⟨hu.1,hu.2.1,Nat.odd_iff.mp hu.2.2⟩

theorem scaleBounds72 (m : Nat) (hm : 1≤m ∧ m≤27) :
    0<scale72 m ∧ 2*scale72 m<970000000000000 := by
  unfold scale72
  constructor
  · have Hm : 0<m := by omega
    positivity
  · have H := Nat.pow_le_pow_left hm.2 5
    have H' := Nat.mul_le_mul_right 120 H
    omega

#print axioms Stage72.rootIdentity72
#print axioms Stage72.coeffBound72
end Stage72
