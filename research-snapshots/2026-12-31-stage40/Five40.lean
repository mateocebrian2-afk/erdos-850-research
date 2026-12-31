import FiveMod40
namespace Erdos850.N40
open Finset Nat Quintic850.N39
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxHeartbeats 1500000

def witness5 (n : ℕ) (s : Bool) (L S : ℤ) : ℤ :=
  ∑ j ∈ range (n+1), (factor n (n-j) s:ℤ)*(n.descFactorial j:ℤ)*L^(n-j)*S^j

theorem factorialWitness (n : ℕ) (s : Bool) (L S : ℤ) :
    (n.factorial:ℤ)*homogeneous n (coeff n s) (5*L) S = (D5 n:ℤ)*witness5 n s L S := by
  unfold homogeneous witness5
  rw [←sum_range_reflect (fun k : ℕ => (coeff n s k:ℤ)*(5*L)^k*S^(n-k)) (n+1)]
  simp only [Nat.add_sub_cancel]
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j≤n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hk : n-j≤n := by omega
  have F : ((n-j).factorial:ℤ)*(n.descFactorial j:ℤ)=(n.factorial:ℤ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hj'
  have C : (5:ℤ)^(n-j)*((n-j).factorial:ℤ)*(coeff n s (n-j):ℤ)=
      (D5 n:ℤ)*(factor n (n-j) s:ℤ) := by
    exact_mod_cast (show 5^(n-j)*(n-j).factorial*coeff n s (n-j)=D5 n*factor n (n-j) s
      from coeffEquation hk s)
  rw [show n-(n-j)=j by omega,mul_pow,←F]
  calc
    _ = (5^(n-j)*((n-j).factorial:ℤ)*(coeff n s (n-j):ℤ))*(n.descFactorial j:ℤ)*L^(n-j)*S^j := by ring
    _ = _ := by rw [C];ring

theorem witnessDvd {n : ℕ} (s : Bool) {L S : ℤ}
    (h : (5:ℤ)^(n+1)∣homogeneous n (coeff n s) (5*L) S) :
    (5:ℤ)∣witness5 n s L S := by
  have V : (5:ℤ)^padicValNat 5 (n.factorial)∣(n.factorial:ℤ) := by
    exact_mod_cast (pow_padicValNat_dvd (p:=5) (n:=n.factorial))
  have E := mul_dvd_mul V h
  rw [←pow_add,factorialWitness,show padicValNat 5 (n.factorial)+(n+1)=n+padicValNat 5 (n.factorial)+1 by omega,
    D5,Nat.cast_pow,Nat.cast_ofNat,pow_succ] at E
  exact (mul_dvd_mul_iff_left (by positivity)).mp E

def sign5 (s : Bool) : ZMod 5 := if s then 1 else -1

theorem factorCast5 {n k : ℕ} (hk : k≤n) (s : Bool) :
    (factor n k s:ZMod 5) = (sign5 s)^k*((2*n-k).choose n:ZMod 5) := by
  unfold factor
  rw [Nat.cast_mul,Nat.cast_prod]
  congr 1
  rw [←show (∏ _i ∈ range k, sign5 s)=sign5 s^k by rw [prod_const,card_range]]
  apply prod_congr rfl
  intro i hi
  have hi' : i<k := mem_range.mp hi
  have hn : i<n := by omega
  cases s
  · simp only [Bool.false_eq_true,if_false,sign5]
    rw [Nat.cast_sub (by omega : 5*i≤5*n-1),Nat.cast_sub (by omega : 1≤5*n),
      Nat.cast_mul,Nat.cast_mul]
    rw [show ((5:ℕ):ZMod 5)=0 by decide]
    simp
  · simp only [if_true,sign5]
    rw [Nat.cast_sub (by omega : 5*i≤5*n+1),Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    rw [show ((5:ℕ):ZMod 5)=0 by decide]
    simp

theorem sign5Ne (s : Bool) : sign5 s≠0 := by cases s <;> decide

theorem witnessCast5 (n : ℕ) (s : Bool) {L S : ℤ} (hL : (L:ZMod 5)≠0) :
    (witness5 n s L S:ZMod 5) =
      (sign5 s*(L:ZMod 5))^n * reduced5 (n:ZMod 5) ((S:ZMod 5)/(sign5 s*(L:ZMod 5))) := by
  have hU : sign5 s*(L:ZMod 5)≠0 := mul_ne_zero (sign5Ne s) hL
  rw [←reducedIdentity,mul_sum,witness5]
  push_cast
  apply sum_congr rfl
  intro j hj
  have hj' : j≤n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [factorCast5 (by omega),show 2*n-(n-j)=n+j by omega,Nat.choose_symm_add]
  have E : (sign5 s*(L:ZMod 5))^n *((S:ZMod 5)/(sign5 s*(L:ZMod 5)))^j =
      (sign5 s*(L:ZMod 5))^(n-j)*(S:ZMod 5)^j := by
    rw [div_pow,show (sign5 s*(L:ZMod 5))^n =
      (sign5 s*(L:ZMod 5))^(n-j)*(sign5 s*(L:ZMod 5))^j by
        rw [←pow_add,show n-j+j=n by omega]]
    field_simp
  calc
    _ = (n.descFactorial j:ZMod 5)*((n+j).choose j:ZMod 5) *
          ((sign5 s*(L:ZMod 5))^(n-j)*(S:ZMod 5)^j) := by rw [mul_pow]; ring
    _ = _ := by rw [←E]; ring

/-- If the anchor difference has exactly one factor of 5 and S is a
    5-adic unit, the strip5 common factor is sharp at every degree. -/
theorem exactFive {n : ℕ} {L S : ℤ} (hL : ¬(5:ℤ)∣L) (hS : ¬(5:ℤ)∣S) :
    ((5:ℤ)^n∣homogeneous n (coeff n true) (5*L) S) ∧
    ((5:ℤ)^n∣homogeneous n (coeff n false) (5*L) S) ∧
    ¬ ((5:ℤ)^(n+1)∣homogeneous n (coeff n true) (5*L) S ∧
       (5:ℤ)^(n+1)∣homogeneous n (coeff n false) (5*L) S) := by
  refine ⟨strip5 true (dvd_mul_right _ _),strip5 false (dvd_mul_right _ _),?_⟩
  rintro ⟨H1,H2⟩
  have hL' : (L:ZMod 5)≠0 := fun h => hL ((ZMod.intCast_zmod_eq_zero_iff_dvd L 5).mp h)
  have hS' : (S:ZMod 5)≠0 := fun h => hS ((ZMod.intCast_zmod_eq_zero_iff_dvd S 5).mp h)
  have E1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (witness5 n true L S) 5).mpr (witnessDvd true H1)
  have E2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (witness5 n false L S) 5).mpr (witnessDvd false H2)
  rw [witnessCast5 n true hL'] at E1
  rw [witnessCast5 n false hL'] at E2
  simp only [sign5,if_true,one_mul] at E1
  simp only [sign5,Bool.false_eq_true,if_false,neg_one_mul,div_neg] at E2
  have P1 := (mul_eq_zero.mp E1).resolve_left (pow_ne_zero _ hL')
  have P2 := (mul_eq_zero.mp E2).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hL'))
  exact reducedNoCommon (n:ZMod 5) ((S:ZMod 5)/(L:ZMod 5)) (div_ne_zero hS' hL') ⟨P1,P2⟩

end Erdos850.N40
#print axioms Erdos850.N40.factorialWitness
#print axioms Erdos850.N40.witnessCast5
#print axioms Erdos850.N40.exactFive
