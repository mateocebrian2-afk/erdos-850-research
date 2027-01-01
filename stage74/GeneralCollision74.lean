import HalfNormalized74
import HighTail71
namespace Stage74
open Stage70 Stage71 Stage73 Finset
set_option maxHeartbeats 0

/-- An elementary 2-adic power lift, with no numerical valuation premise. -/
theorem powTwoLift74 (X : Int) (a s : Nat) (ha : 0<a)
    (h : (2:Int)^a∣X-1) : (2:Int)^(a+s)∣X^(2^s)-1 := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    let Y := X^(2^s)
    change (2:Int)^(a+s)∣Y-1 at ih
    have H2 : (2:Int)∣Y-1 := (dvd_pow_self _ (by omega)).trans ih
    have Hplus : (2:Int)∣Y+1 := by
      have H := dvd_add H2 (dvd_refl (2:Int))
      convert H using 1 <;> ring
    have Hprod := Int.mul_dvd_mul ih Hplus
    rw [←pow_succ] at Hprod
    have He : (Y-1)*(Y+1)=Y^2-1 := by ring
    rw [He] at Hprod
    unfold Y at Hprod
    simpa [pow_succ 2,pow_mul,Nat.add_assoc] using Hprod

/-- Noncollision generalizes to every root of order 2^s for which the
    polynomial has the stated denominator-cleared 2-adic digit. -/
theorem noCollisionGeneral74 (p q a b c d t u Z M s : Nat) (eps S : Int)
    (hpodd : Odd p) (hM : 0<M) (ha : s<a) (hs : 0<s) (hca : c<a)
    (htu : u≤t) (heps : eps^2=1)
    (hT : 3^(t-u)=Z^(2^s))
    (hSmod : ((M*2^(a-s):Nat):Int)∣S-(M:Int))
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    (M:Int)*(Z:Int)≠eps*S := by
  intro hcol
  have hMpos : 0<(M:Int) := by exact_mod_cast hM
  have hS : S=eps*(M:Int)*(Z:Int) := by linear_combination -eps*hcol-S*heps
  obtain ⟨W,HW⟩ := hSmod
  rw [hS] at HW
  push_cast at HW
  have H1 : eps*(Z:Int)-1=(2:Int)^(a-s)*W := by
    apply mul_left_cancel₀ hMpos.ne'
    linear_combination HW
  have hdiv1 : (2:Int)^(a-s)∣eps*(Z:Int)-1 := ⟨W,H1⟩
  have H4 := powTwoLift74 (eps*(Z:Int)) (a-s) s (by omega) hdiv1
  have hepsP : eps^(2^s)=1 := by
    conv_lhs => rw [show s=s-1+1 by omega,pow_succ 2,Nat.mul_comm,pow_mul,heps]
    simp
  rw [Nat.sub_add_cancel ha.le,mul_pow,hepsP,one_mul] at H4
  let X := (p:Int)^b*(2:Int)^a
  have H5 : (2:Int)^a∣(1+X)^u-1 := by
    have H : (2:Int)^a∣(1+X)-1 := by rw [add_sub_cancel_left]; exact dvd_mul_left _ _
    exact H.trans (sub_one_dvd_pow_sub_one (1+X) u)
  obtain ⟨R,HR⟩ := H4
  obtain ⟨V,HV⟩ := H5
  have H6 : (2:Int)^a∣(Z:Int)^(2^s)*(1+X)^u-1 := by
    refine ⟨R*(1+X)^u+V,?_⟩
    linear_combination (1+X)^u*HR+HV
  have Hnat := shifted70 p q a b c d t u htu hx hy
  rw [hT] at Hnat
  have HI := congrArg Int.ofNat Hnat
  push_cast at HI
  have H7 : (Z:Int)^(2^s)*(1+X)^u-1=(2:Int)^c*(p:Int)^d := by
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
  rcases H11 with ⟨v,hv⟩
  omega

theorem highBaseTwo74 (s u j : Nat) (hs : s=2∨s=3)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hj : 0<j) (hj6 : j<6) :
    highScale71*2^(5-s)∣highCoeff71 (2^s) u j*32^j := by
  have Htab : ∀ (v : Fin 4) (w : Fin 16) (z : Fin 6), (v.val=2∨v.val=3) →
    (3≤w.val ∧ w.val≤15 ∧ w.val%2=1) → 0<z.val →
    highScale71*2^(5-v.val)∣highCoeff71 (2^v.val) w.val z.val*32^z.val := by decide
  exact Htab ⟨s,by omega⟩ ⟨u,by have := hu.2.1; omega⟩ ⟨j,hj6⟩ hs ⟨hu.1,hu.2.1,Nat.odd_iff.mp hu.2.2⟩ hj

theorem highDigitTwo74 (a s u j : Nat) (ha : 5≤a) (hs : s=2∨s=3)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hj : 0<j) (hj6 : j<6) :
    highScale71*2^(a-s)∣highCoeff71 (2^s) u j*(2^a)^j := by
  have H := highBaseTwo74 s u j hs hu hj hj6
  have H' : (2:Nat)^(a-5)∣((2:Nat)^(a-5))^j := dvd_pow_self _ hj.ne'
  have Hmul := Nat.mul_dvd_mul H H'
  have e1 : highScale71*2^(a-s)=(highScale71*2^(5-s))*2^(a-5) := by
    rw [mul_assoc,←pow_add]
    congr 2
    omega
  have e2 : highCoeff71 (2^s) u j*(2^a)^j=highCoeff71 (2^s) u j*32^j*((2:Nat)^(a-5))^j := by
    rw [mul_assoc,←mul_pow,show (32:Nat)=2^5 by decide,←pow_add,Nat.add_sub_cancel' ha]
  rwa [e1,e2]

theorem highTailTwo74 (p a b s u k : Nat) (ha : 5≤a) (hs : s=2∨s=3)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : 0<k) (hk6 : k≤6) :
    ((highScale71*2^(a-s):Nat):Int)∣
      highTail71 (2^s) u k (((p^b:Nat):Int)*((2^a:Nat):Int))-(highScale71:Int) := by
  let X := ((p^b:Nat):Int)*((2^a:Nat):Int)
  have hm : 2^s=4∨2^s=8 := by rcases hs with rfl|rfl <;> decide
  change _ ∣ highTail71 (2^s) u k X-(highScale71:Int)
  unfold highTail71
  rw [show k=1+(k-1) by omega,Finset.sum_range_add]
  simp only [Finset.sum_range_one,pow_zero,one_mul,mul_one,highConst71 (2^s) u hm hu,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  have hj' : j+1<k := by have H := Finset.mem_range.mp hj; omega
  have H := highDigitTwo74 a s u (1+j) ha hs hu (by omega) (by omega)
  have HI := Int.natCast_dvd_natCast.mpr H
  push_cast at HI
  have HH := dvd_mul_of_dvd_right HI ((p:Int)^(b*(1+j)))
  have HH' := dvd_mul_of_dvd_right HH ((-1:Int)^(1+j))
  simpa [X,mul_pow,←pow_mul,mul_assoc,mul_left_comm,mul_comm] using HH'

#print axioms Stage74.powTwoLift74
#print axioms Stage74.noCollisionGeneral74
#print axioms Stage74.highTailTwo74
end Stage74
