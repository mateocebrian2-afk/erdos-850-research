import Link39
namespace Quintic850.N39
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000
open Cubic850.N38

def delta (s : Bool) : ℚ := if s then 1 else -1

theorem castFactor {n k : ℕ} (hk : k≤n) (s : Bool) :
    (factor n k s:ℚ) = tailBlock 5 (delta s) n k * ((2*n-k).choose n:ℚ) := by
  unfold factor tailBlock
  rw [Nat.cast_mul,Nat.cast_prod]
  congr 1
  apply prod_congr rfl
  intro i hi
  have H := mem_range.mp hi
  cases s
  · simp only [Bool.false_eq_true,if_false,delta,Nat.cast_ofNat]
    push_cast [Nat.cast_sub (show 5*i≤5*n-1 by omega),Nat.cast_sub (show 1≤5*n by omega)]
    ring
  · simp only [if_true,delta,Nat.cast_ofNat]
    push_cast [Nat.cast_sub (show 5*i≤5*n+1 by omega)]
    ring

theorem castCoeff {n k : ℕ} (hk : k≤n) (s : Bool) :
    (coeff n s k:ℚ) =
      (D5 n:ℚ)*Ring.choose ((n:ℚ)+delta s/5) k*((2*n-k).choose n:ℚ) := by
  have E := congrArg (fun x : ℕ => (x:ℚ)) (coeffEquation hk s)
  simp only [Nat.cast_mul,castFactor hk s] at E
  have H : (den k:ℚ)=5^k*(k.factorial:ℚ) := by unfold den; push_cast; ring
  rw [H] at E
  rw [chooseTail]
  have h : (5:ℚ)^k*(k.factorial:ℚ)≠0 := by positivity
  -- put the right side over the common denominator
  rw [show (D5 n:ℚ)*(tailBlock 5 (delta s) n k / (5^k*(k.factorial:ℚ)))*((2*n-k).choose n:ℚ) =
    ((D5 n:ℚ)*tailBlock 5 (delta s) n k*((2*n-k).choose n:ℚ))/(5^k*(k.factorial:ℚ)) by ring]
  apply (eq_div_iff h).mpr
  linear_combination E

def intZ (n : ℕ) (s : Bool) : ℤ[X] :=
  ∑ k ∈ range (n+1), C (coeff n s k:ℤ)*X^k

theorem intZMap (n : ℕ) (s : Bool) :
    (intZ n s).map (Int.castRingHom ℚ) = C (D5 n:ℚ) *
      ZPoly ((n:ℚ)+delta s/5) ((n:ℚ)-delta s/5) n := by
  unfold intZ ZPoly
  rw [Polynomial.map_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k≤n := by have := mem_range.mp hk;omega
  simp only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,←mul_assoc,← map_mul]
  simp only [map_natCast]
  change C (coeff n s k:ℚ)*X^k =
    C ((D5 n:ℚ)*Ring.choose ((n:ℚ)+delta s/5) k *
    Ring.choose ((n:ℚ)+delta s/5+((n:ℚ)-delta s/5)-k) (n-k))*X^k
  rw [castCoeff hk' s]
  congr 2
  have E : (n:ℚ)+delta s/5+((n:ℚ)-delta s/5)-k = ((2*n-k:ℕ):ℚ) := by
    push_cast [Nat.cast_sub (show k≤2*n by omega)]
    ring
  rw [E,Ring.choose_natCast]
  have H := Nat.choose_symm (by omega : n≤2*n-k)
  rw [show 2*n-k-n=n-k by omega] at H
  rw [H]

end
end Quintic850.N39
#print axioms Quintic850.N39.castCoeff
#print axioms Quintic850.N39.intZMap
