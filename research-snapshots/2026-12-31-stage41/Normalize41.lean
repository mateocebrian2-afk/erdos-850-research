import Link41
import Normalize39
import PrimeIntegral40
namespace Erdos850.N41
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000
open Cubic850.N38 Quintic850.N39 Erdos850.N40

theorem castPrimeFactor {p n k : ℕ} (hp : p.Prime) (hk : k≤n) (s : Bool) :
    (primeFactor p n k s:ℚ) = tailBlock p (delta s) n k * ((2*n-k).choose n:ℚ) := by
  unfold primeFactor tailBlock
  rw [Nat.cast_mul,Nat.cast_prod]
  congr 1
  apply prod_congr rfl
  intro i hi
  have H := mem_range.mp hi
  have hp2 := hp.two_le
  have h := Nat.mul_le_mul_left p (show i+1≤n by omega)
  rw [Nat.mul_add,mul_one] at h
  cases s
  · simp only [Bool.false_eq_true,if_false,delta,Nat.cast_ofNat]
    push_cast [Nat.cast_sub (show p*i≤p*n-1 by omega),Nat.cast_sub (show 1≤p*n by omega)]
    ring
  · simp only [if_true,delta,Nat.cast_ofNat]
    push_cast [Nat.cast_sub (show p*i≤p*n+1 by omega)]
    ring

theorem castPrimeCoeff {p n k : ℕ} (hp : p.Prime) (hk : k≤n) (s : Bool) :
    (primeCoeff p n s k:ℚ) =
      (primeD p n:ℚ)*Ring.choose ((n:ℚ)+delta s/(p:ℚ)) k*((2*n-k).choose n:ℚ) := by
  have E := congrArg (fun x : ℕ => (x:ℚ)) (primeEquation hp hk s)
  simp only [Nat.cast_mul,castPrimeFactor hp hk s] at E
  have H : (primeDen p k:ℚ)=(p:ℚ)^k*(k.factorial:ℚ) := by unfold primeDen; push_cast; ring
  rw [H] at E
  rw [chooseTailPrime hp.pos]
  have hp0 : 0<(p:ℚ) := by exact_mod_cast hp.pos
  have h : (p:ℚ)^k*(k.factorial:ℚ)≠0 := by positivity
  -- put the right side over the common denominator
  rw [show (primeD p n:ℚ)*(tailBlock p (delta s) n k / ((p:ℚ)^k*(k.factorial:ℚ)))*((2*n-k).choose n:ℚ) =
    ((primeD p n:ℚ)*tailBlock p (delta s) n k*((2*n-k).choose n:ℚ))/((p:ℚ)^k*(k.factorial:ℚ)) by ring]
  apply (eq_div_iff h).mpr
  linear_combination E

def primeIntZ (p n : ℕ) (s : Bool) : ℤ[X] :=
  ∑ k ∈ range (n+1), C (primeCoeff p n s k:ℤ)*X^k

theorem primeIntZMap {p : ℕ} (hp : p.Prime) (n : ℕ) (s : Bool) :
    (primeIntZ p n s).map (Int.castRingHom ℚ) = C (primeD p n:ℚ) *
      ZPoly ((n:ℚ)+delta s/(p:ℚ)) ((n:ℚ)-delta s/(p:ℚ)) n := by
  unfold primeIntZ ZPoly
  rw [Polynomial.map_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k≤n := by have := mem_range.mp hk;omega
  simp only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,←mul_assoc,← map_mul]
  simp only [map_natCast]
  change C (primeCoeff p n s k:ℚ)*X^k =
    C ((primeD p n:ℚ)*Ring.choose ((n:ℚ)+delta s/(p:ℚ)) k *
    Ring.choose ((n:ℚ)+delta s/(p:ℚ)+((n:ℚ)-delta s/(p:ℚ))-k) (n-k))*X^k
  rw [castPrimeCoeff hp hk' s]
  congr 2
  have E : (n:ℚ)+delta s/(p:ℚ)+((n:ℚ)-delta s/(p:ℚ))-k = ((2*n-k:ℕ):ℚ) := by
    push_cast [Nat.cast_sub (show k≤2*n by omega)]
    ring
  rw [E,Ring.choose_natCast]
  have H := Nat.choose_symm (by omega : n≤2*n-k)
  rw [show 2*n-k-n=n-k by omega] at H
  rw [H]

end
end Erdos850.N41
#print axioms Erdos850.N41.castPrimeCoeff
#print axioms Erdos850.N41.primeIntZMap
