import PrimeIntegral40
import PrimeBessel40
namespace Erdos850.N40
open Finset Nat Quintic850.N39 Polynomial
set_option maxHeartbeats 1500000

def primeWitness (p n : ℕ) (s : Bool) (L S : ℤ) : ℤ :=
  ∑ j ∈ range (n+1), (primeFactor p n (n-j) s:ℤ)*(n.descFactorial j:ℤ)*L^(n-j)*S^j

theorem factorialWitnessPrime (p n : ℕ) [Fact p.Prime] (s : Bool) (L S : ℤ) :
    (n.factorial:ℤ)*homogeneous n (primeCoeff p n s) ((p:ℤ)*L) S = (primeD p n:ℤ)*primeWitness p n s L S := by
  unfold homogeneous primeWitness
  rw [←sum_range_reflect (fun k : ℕ => (primeCoeff p n s k:ℤ)*((p:ℤ)*L)^k*S^(n-k)) (n+1)]
  simp only [Nat.add_sub_cancel]
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j≤n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hk : n-j≤n := by omega
  have F : ((n-j).factorial:ℤ)*(n.descFactorial j:ℤ)=(n.factorial:ℤ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hj'
  have C : (p:ℤ)^(n-j)*((n-j).factorial:ℤ)*(primeCoeff p n s (n-j):ℤ)=
      (primeD p n:ℤ)*(primeFactor p n (n-j) s:ℤ) := by
    exact_mod_cast (show p^(n-j)*(n-j).factorial*primeCoeff p n s (n-j)=primeD p n*primeFactor p n (n-j) s
      from primeEquation (Fact.out (p:=p.Prime)) hk s)
  rw [show n-(n-j)=j by omega,mul_pow,←F]
  calc
    _ = ((p:ℤ)^(n-j)*((n-j).factorial:ℤ)*(primeCoeff p n s (n-j):ℤ))*(n.descFactorial j:ℤ)*L^(n-j)*S^j := by ring
    _ = _ := by rw [C];ring

theorem witnessDvdPrime {p n : ℕ} [Fact p.Prime] (s : Bool) {L S : ℤ}
    (h : (p:ℤ)^(n+1)∣homogeneous n (primeCoeff p n s) ((p:ℤ)*L) S) :
    (p:ℤ)∣primeWitness p n s L S := by
  have hp0 := (Fact.out (p:=p.Prime)).pos
  have V : (p:ℤ)^padicValNat p (n.factorial)∣(n.factorial:ℤ) := by
    exact_mod_cast (pow_padicValNat_dvd (p:=p) (n:=n.factorial))
  have E := mul_dvd_mul V h
  rw [←pow_add,factorialWitnessPrime,show padicValNat p (n.factorial)+(n+1)=n+padicValNat p (n.factorial)+1 by omega,
    primeD,Nat.cast_pow,pow_succ] at E
  exact (mul_dvd_mul_iff_left (by positivity)).mp E

def primeSign (p : ℕ) (s : Bool) : ZMod p := if s then 1 else -1

theorem signSquare (p : ℕ) (s : Bool) : primeSign p s * primeSign p s=1 := by cases s <;> simp [primeSign]

theorem factorCastPrime {p n k : ℕ} [Fact p.Prime] (hk : k≤n) (s : Bool) :
    (primeFactor p n k s:ZMod p) = (primeSign p s)^k*((2*n-k).choose n:ZMod p) := by
  have hp := Fact.out (p:=p.Prime)
  have hp2 := hp.two_le
  unfold primeFactor
  rw [Nat.cast_mul,Nat.cast_prod]
  congr 1
  rw [←show (∏ _i ∈ range k, primeSign p s)=primeSign p s^k by rw [prod_const,card_range]]
  apply prod_congr rfl
  intro i hi
  have hi' : i<k := mem_range.mp hi
  have hn : i<n := by omega
  have h := Nat.mul_le_mul_left p (show i+1≤n by omega)
  rw [Nat.mul_add,mul_one] at h
  have hP : (p:ZMod p)=0 := (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl _)
  cases s
  · simp only [Bool.false_eq_true,if_false,primeSign]
    rw [Nat.cast_sub (by omega : p*i≤p*n-1),Nat.cast_sub (by omega : 1≤p*n),
      Nat.cast_mul,Nat.cast_mul,hP]
    simp
  · simp only [if_true,primeSign]
    rw [Nat.cast_sub (by omega : p*i≤p*n+1),Nat.cast_add,Nat.cast_mul,Nat.cast_mul,hP]
    simp

theorem primeSignNe (p : ℕ) [Fact p.Prime] (s : Bool) : primeSign p s≠0 := by
  cases s <;> simp [primeSign]

theorem witnessCastPrime (p n : ℕ) [Fact p.Prime] (s : Bool) {L S : ℤ} (hL : (L:ZMod p)≠0) :
    (primeWitness p n s L S:ZMod p) =
      (primeSign p s*(L:ZMod p))^n * (bessel n (primeSign p s)).eval ((S:ZMod p)/(L:ZMod p)) := by
  have hU : primeSign p s*(L:ZMod p)≠0 := mul_ne_zero (primeSignNe p s) hL
  rw [bessel,eval_finset_sum,mul_sum,primeWitness]
  push_cast
  apply sum_congr rfl
  intro j hj
  have hj' : j≤n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [factorCastPrime (by omega),show 2*n-(n-j)=n+j by omega,Nat.choose_symm_add,
    eval_mul,eval_C,eval_pow,eval_X]
  have E : (primeSign p s*(L:ZMod p))^n * (primeSign p s)^j *((S:ZMod p)/(L:ZMod p))^j =
      (primeSign p s*(L:ZMod p))^(n-j)*(S:ZMod p)^j := by
    have H : (primeSign p s*(L:ZMod p))^j*(primeSign p s)^j=(L:ZMod p)^j := by
      rw [←mul_pow,show primeSign p s*(L:ZMod p)*primeSign p s=(primeSign p s*primeSign p s)*(L:ZMod p) by ring,signSquare,one_mul]
    rw [show (primeSign p s*(L:ZMod p))^n =
      (primeSign p s*(L:ZMod p))^(n-j)*(primeSign p s*(L:ZMod p))^j by
        rw [←pow_add,show n-j+j=n by omega],div_pow]
    calc
      _ = (primeSign p s*(L:ZMod p))^(n-j)*((primeSign p s*(L:ZMod p))^j*(primeSign p s)^j)*
          ((S:ZMod p)^j/(L:ZMod p)^j) := by ring
      _ = _ := by rw [H]; field_simp
  unfold besselCoeff
  push_cast
  calc
    _ = (n.descFactorial j:ZMod p)*((n+j).choose j:ZMod p) *
          ((primeSign p s*(L:ZMod p))^(n-j)*(S:ZMod p)^j) := by rw [mul_pow]; ring
    _ = _ := by rw [←E]; ring

/-- Sharp common denominator cancellation at every prime exponent.
    No unproved hypothesis on the coefficients, degree, or residue class. -/
theorem exactPrimeStrip {p n : ℕ} [Fact p.Prime] {L S : ℤ} (hL : ¬(p:ℤ)∣L) :
    ((p:ℤ)^n∣homogeneous n (primeCoeff p n true) ((p:ℤ)*L) S) ∧
    ((p:ℤ)^n∣homogeneous n (primeCoeff p n false) ((p:ℤ)*L) S) ∧
    ¬ ((p:ℤ)^(n+1)∣homogeneous n (primeCoeff p n true) ((p:ℤ)*L) S ∧
       (p:ℤ)^(n+1)∣homogeneous n (primeCoeff p n false) ((p:ℤ)*L) S) := by
  have hp := Fact.out (p:=p.Prime)
  refine ⟨primeStrip hp true (dvd_mul_right _ _),primeStrip hp false (dvd_mul_right _ _),?_⟩
  rintro ⟨H1,H2⟩
  have hL' : (L:ZMod p)≠0 := fun h => hL ((ZMod.intCast_zmod_eq_zero_iff_dvd L p).mp h)
  have E1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (primeWitness p n true L S) p).mpr (witnessDvdPrime true H1)
  have E2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (primeWitness p n false L S) p).mpr (witnessDvdPrime false H2)
  rw [witnessCastPrime p n true hL'] at E1
  rw [witnessCastPrime p n false hL'] at E2
  simp only [primeSign,if_true,one_mul] at E1
  simp only [primeSign,Bool.false_eq_true,if_false,neg_one_mul] at E2
  have P1 := (mul_eq_zero.mp E1).resolve_left (pow_ne_zero _ hL')
  have P2 := (mul_eq_zero.mp E2).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hL'))
  exact besselPrimeNoCommon p n ((S:ZMod p)/(L:ZMod p)) ⟨P1,P2⟩

end Erdos850.N40
#print axioms Erdos850.N40.factorialWitnessPrime
#print axioms Erdos850.N40.witnessCastPrime
#print axioms Erdos850.N40.exactPrimeStrip
