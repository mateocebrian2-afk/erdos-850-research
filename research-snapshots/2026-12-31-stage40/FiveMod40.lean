import Integral39
import Mathlib.Algebra.Field.ZMod
namespace Erdos850.N40
open Finset Nat
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxHeartbeats 1500000

def fall5 (r : ZMod 5) (j : ℕ) : ZMod 5 :=
  ∏ i ∈ range j, (r-(i:ZMod 5))

theorem fallCast (n j : ℕ) : (n.descFactorial j:ZMod 5)=fall5 (n:ZMod 5) j := by
  by_cases hj : j≤n
  · rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod,fall5]
    apply prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (by have := mem_range.mp hi;omega : i≤n)]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,fall5]
    symm
    have hi : n∈range j := mem_range.mpr (by omega)
    exact Finset.prod_eq_zero hi (by simp)

theorem fallLarge (r : ZMod 5) {j : ℕ} (hj : 5≤j) : fall5 r j=0 := by
  unfold fall5
  have hi : r.val ∈ range j := mem_range.mpr (lt_of_lt_of_le (ZMod.val_lt r) hj)
  exact Finset.prod_eq_zero hi (by rw [ZMod.natCast_zmod_val,sub_self])

theorem smallFactUnit {j : ℕ} (hj : j<5) : (j.factorial:ZMod 5)≠0 := by
  interval_cases j <;> decide

theorem chooseSmall (n : ℕ) {j : ℕ} (hj : j<5) :
    ((n+j).choose j:ZMod 5)=fall5 ((n:ZMod 5)+j) j / (j.factorial:ZMod 5) := by
  have E := Nat.descFactorial_eq_factorial_mul_choose (n+j) j
  have E' : ((n+j).descFactorial j:ZMod 5)=(j.factorial:ZMod 5)*((n+j).choose j:ZMod 5) := by rw [E,Nat.cast_mul]
  rw [fallCast,Nat.cast_add] at E'
  rw [eq_div_iff (smallFactUnit hj),mul_comm]
  exact E'.symm

def inverseFact5 (j : ℕ) : ZMod 5 :=
  if j=2 then 3 else if j=4 then 4 else 1

theorem inverseFactSpec {j : ℕ} (hj : j<5) :
    (j.factorial:ZMod 5)*inverseFact5 j=1 := by
  interval_cases j <;> decide

theorem divFact5 (a : ZMod 5) {j : ℕ} (hj : j<5) :
    a/(j.factorial:ZMod 5)=a*inverseFact5 j := by
  apply (div_eq_iff (smallFactUnit hj)).mpr
  rw [mul_assoc,mul_comm (inverseFact5 j),inverseFactSpec hj,mul_one]

def reduced5 (r x : ZMod 5) : ZMod 5 :=
  ∑ j ∈ range 5, fall5 r j * (fall5 (r+j) j * inverseFact5 j) * x^j

theorem reducedIdentity (n : ℕ) (x : ZMod 5) :
    (∑ j ∈ range (n+1), (n.descFactorial j:ZMod 5)*((n+j).choose j:ZMod 5)*x^j) =
      reduced5 (n:ZMod 5) x := by
  let f : ℕ → ZMod 5 := fun j => fall5 (n:ZMod 5) j *
    (fall5 ((n:ZMod 5)+j) j * inverseFact5 j) * x^j
  have H (j : ℕ) : (n.descFactorial j:ZMod 5)*((n+j).choose j:ZMod 5)*x^j = f j := by
    rw [fallCast]
    by_cases hj : j<5
    · rw [chooseSmall n hj,divFact5 _ hj]
    · unfold f
      simp only [fallLarge _ (by omega : 5≤j),zero_mul]
  simp only [H,reduced5]
  change (∑ j ∈ range (n+1), f j) = ∑ j ∈ range 5, f j
  by_cases hn : 5≤n+1
  · symm
    apply sum_subset (range_mono hn)
    intro j h1 h2
    have hj : 5≤j := by simpa [mem_range] using h2
    simp [f,fallLarge _ hj]
  · apply sum_subset (range_mono (by omega))
    intro j h1 h2
    have hj : n<j := by simp only [mem_range,not_lt] at h2;omega
    have E : n.descFactorial j=0 := Nat.descFactorial_eq_zero_iff_lt.mpr hj
    rw [←H,E,Nat.cast_zero,zero_mul,zero_mul]

/-- A finite calculation in F_5, checked without native_decide. -/
theorem reducedNoCommon (r x : ZMod 5) (hx : x≠0) :
    ¬ (reduced5 r x=0 ∧ reduced5 r (-x)=0) := by
  fin_cases r <;> fin_cases x <;> first | contradiction |
    (simp only [reduced5,fall5,sum_range_succ,sum_range_zero,prod_range_succ,prod_range_zero];
     decide)

end Erdos850.N40
#print axioms Erdos850.N40.reducedIdentity
#print axioms Erdos850.N40.reducedNoCommon
