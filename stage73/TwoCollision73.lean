import SquareBudget71
import Mathlib.Algebra.Ring.GeomSum
namespace Stage73
open Finset Stage70 Stage71
set_option maxHeartbeats 0

/-- After clearing the half-binomial coefficients, every nonconstant
    term is divisible by M*16 at the baseline X divisible by 32. -/
theorem baselineTwo73 (u j : Nat) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hj : 0<j) (hj10 : j<10) :
    scale70*16∣halfCoeff70 u j*32^j := by
  have Htab : ∀ (v : Fin 16) (w : Fin 10), (3≤v.val ∧ v.val≤15 ∧ v.val%2=1) →
    0<w.val → scale70*16∣halfCoeff70 v.val w.val*32^w.val := by decide
  exact Htab ⟨u,by have := hu.2.1; omega⟩ ⟨j,hj10⟩ ⟨hu.1,hu.2.1,Nat.odd_iff.mp hu.2.2⟩ hj

theorem twoDigit73 (a u j : Nat) (ha : 5≤a) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hj : 0<j) (hj10 : j<10) :
    scale70*2^(a-1)∣halfCoeff70 u j*(2^a)^j := by
  have H := baselineTwo73 u j hu hj hj10
  have H' : (2:Nat)^(a-5)∣((2:Nat)^(a-5))^j := dvd_pow_self _ hj.ne'
  have Hmul := Nat.mul_dvd_mul H H'
  have e1 : scale70*2^(a-1)=(scale70*16)*2^(a-5) := by
    rw [mul_assoc,show (16:Nat)=2^4 by decide,←pow_add]
    congr 2
    omega
  have e2 : halfCoeff70 u j*(2^a)^j=halfCoeff70 u j*32^j*((2:Nat)^(a-5))^j := by
    rw [mul_assoc,←mul_pow,show (32:Nat)=2^5 by decide,←pow_add,Nat.add_sub_cancel' ha]
  rwa [e1,e2]

/-- The scaled polynomial retains the constant digit M modulo M*2^(a-1). -/
theorem tailTwo73 (p a b u k : Nat) (ha : 5≤a) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hk : 0<k) (hk10 : k≤10) :
    ((scale70*2^(a-1):Nat):Int)∣halfTail70 u k (((p^b:Nat):Int)*((2^a:Nat):Int))-(scale70:Int) := by
  let X := ((p^b:Nat):Int)*((2^a:Nat):Int)
  change _ ∣ halfTail70 u k X-(scale70:Int)
  unfold halfTail70
  rw [show k=1+(k-1) by omega,Finset.sum_range_add]
  simp only [Finset.sum_range_one,pow_zero,one_mul,mul_one,halfConst70 u hu,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  have hj' : j+1<k := by
    have H := Finset.mem_range.mp hj
    omega
  have H := twoDigit73 a u (1+j) ha hu (by omega) (by omega)
  have HI := Int.natCast_dvd_natCast.mpr H
  push_cast at HI
  have HH := dvd_mul_of_dvd_right HI ((p:Int)^(b*(1+j)))
  have HH' := dvd_mul_of_dvd_right HH ((-1:Int)^(1+j))
  simpa [X,mul_pow,←pow_mul,mul_assoc,mul_left_comm,mul_comm] using HH'

/-- The two equations force the square Z² to differ from one
    modulo 2^a, but exact equality with either signed polynomial
    would make it equal to one. -/
theorem noCollision73 (p q a b c d t u Z k : Nat) (eps : Int)
    (hp : p.Prime) (hpodd : Odd p) (ha : 5≤a) (hca : c<a)
    (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hk : 0<k) (hk10 : k≤10) (heps : eps^2=1)
    (hT : 3^(t-u)=Z^2)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    (scale70:Int)*(Z:Int)≠eps*halfTail70 u k (((p^b:Nat):Int)*((2^a:Nat):Int)) := by
  let S := halfTail70 u k (((p^b:Nat):Int)*((2^a:Nat):Int))
  let M := (scale70:Int)
  intro hcol
  change M*(Z:Int)=eps*S at hcol
  have hM : 0<M := by unfold M; decide
  have H := tailTwo73 p a b u k ha hu hk hk10
  change ((scale70*2^(a-1):Nat):Int)∣S-M at H
  push_cast at H
  have hS : S=eps*M*(Z:Int) := by linear_combination -eps*hcol-S*heps
  -- Cancel the known nonzero clearing denominator.
  obtain ⟨W,HW⟩ := H
  rw [hS] at HW
  have H1 : eps*(Z:Int)-1=(2:Int)^(a-1)*W := by
    apply mul_left_cancel₀ hM.ne'
    unfold M
    linear_combination HW
  have hdiv1 : (2:Int)^(a-1)∣eps*(Z:Int)-1 := ⟨W,H1⟩
  have H2 : (2:Int)∣eps*(Z:Int)+1 := by
    have HH := (dvd_pow_self (2:Int) (show a-1≠0 by omega)).trans hdiv1
    have H' := dvd_add HH (dvd_refl (2:Int))
    convert H' using 1 <;> ring
  have H3 := Int.mul_dvd_mul hdiv1 H2
  have H4 : (2:Int)^a∣(Z:Int)^2-1 := by
    have he : (2:Int)^(a-1)*2=(2:Int)^a := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤a)]
    rw [he] at H3
    have Hprod : (eps*(Z:Int)-1)*(eps*(Z:Int)+1)=(Z:Int)^2-1 := by
      linear_combination (Z:Int)^2*heps
    rwa [Hprod] at H3
  let X := (p:Int)^b*(2:Int)^a
  have H5 : (2:Int)^a∣(1+X)^u-1 := by
    have H : (2:Int)^a∣(1+X)-1 := by
      rw [add_sub_cancel_left]
      exact dvd_mul_left _ _
    exact H.trans (sub_one_dvd_pow_sub_one (1+X) u)
  obtain ⟨R,HR⟩ := H4
  obtain ⟨V,HV⟩ := H5
  have H6 : (2:Int)^a∣(Z:Int)^2*(1+X)^u-1 := by
    refine ⟨R*(1+X)^u+V,?_⟩
    linear_combination (1+X)^u*HR+HV
  have Hnat := shifted70 p q a b c d t u htu hx hy
  rw [hT] at Hnat
  have HI := congrArg Int.ofNat Hnat
  push_cast at HI
  have H7 : (Z:Int)^2*(1+X)^u-1=(2:Int)^c*(p:Int)^d := by
    unfold X
    norm_num at HI
    linarith only [HI]
  rw [H7] at H6
  have H8 : (2:Nat)^a∣2^c*p^d := by exact_mod_cast H6
  have H9 : (2:Nat)^(c+1)∣2^c*p^d := (pow_dvd_pow 2 (by omega : c+1≤a)).trans H8
  rw [pow_succ] at H9
  have H10 : 2∣p^d := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(2:Nat)^c) H9
  have H11 := Nat.prime_two.dvd_of_dvd_pow H10
  rcases hpodd with ⟨r,hr⟩
  rcases H11 with ⟨s,hs⟩
  omega

#print axioms Stage73.baselineTwo73
#print axioms Stage73.tailTwo73
#print axioms Stage73.noCollision73
end Stage73
