import Std
namespace Stage49
/-- Exact rational arithmetic for the elementary Taylor-series bounds.
    The analytic Taylor and logarithm facts are applied in the accompanying proof. -/
theorem eBoundRational :
    (1+1+(1:Rat)/2+1/6+1/24+1/120+1/720+8/(7*5040)) < (272:Rat)/100 := by native_decide

theorem logTwoTaylor :
    let x : Rat := 347/500
    2 < 1+x+x^2/2+x^3/6+x^4/24 := by native_decide

theorem logThreeTaylor :
    let x : Rat := 11/10
    3 < 1+x+x^2/2+x^3/6+x^4/24+x^5/120 := by native_decide

theorem coefficientRational :
  let e : Rat := 272/100
  let l2 : Rat := 347/500
  let l3 : Rat := 11/10
  (16/6:Rat)*e^3*9*5*16^4*((3/2:Rat)*e)*
    ((101/5:Rat)+(11/2:Rat)*l3)*l2*l3 < 13100000000 := by native_decide

theorem logArgumentBound : 60*420000000000 < (2:Nat)^45 := by decide

/-- Rational tangent inversion, expressed without real logarithms.
    The hypothesis is the result of multiplying the analytic inequality
    b < 1 + K(30.23+b/N) by 100*N, with N=420 billion and K=13.1 billion. -/
theorem capFromTangent (b : Int)
    (h : b*100*420000000000 <
      100*420000000000 + 13100000000*(3023*420000000000+100*b)) :
    b<420000000000 := by omega

theorem productMinimum (A : Nat)
    (h : A=2162160 ∨ A=2882880 ∨ A=4324320 ∨ A=8648640) :
    465817912560≤A*17*19*23*29 := by
  rcases h with h|h|h|h <;> rw [h] <;> decide

/-- If independent projections force 17,19,23,29, the cap is contradictory. -/
theorem closeByProduct (A B : Nat)
    (hA : A=2162160 ∨ A=2882880 ∨ A=4324320 ∨ A=8648640)
    (hB : 0<B) (hcap : B<420000000000)
    (ha : A∣B) (h17 : 17∣B) (h19 : 19∣B) (h23 : 23∣B) (h29 : 29∣B) : False := by
  have cop17 : A.Coprime 17 := by
    rcases hA with h|h|h|h <;> rw [h] <;> decide
  have cop19 : (A*17).Coprime 19 := by
    rcases hA with h|h|h|h <;> rw [h] <;> decide
  have cop23 : (A*17*19).Coprime 23 := by
    rcases hA with h|h|h|h <;> rw [h] <;> decide
  have cop29 : (A*17*19*23).Coprime 29 := by
    rcases hA with h|h|h|h <;> rw [h] <;> decide
  have d1 := cop17.mul_dvd_of_dvd_of_dvd ha h17
  have d2 := cop19.mul_dvd_of_dvd_of_dvd d1 h19
  have d3 := cop23.mul_dvd_of_dvd_of_dvd d2 h23
  have d4 := cop29.mul_dvd_of_dvd_of_dvd d3 h29
  have lo := Nat.le_of_dvd hB d4
  have low := productMinimum A hA
  omega
end Stage49
#print axioms Stage49.eBoundRational
#print axioms Stage49.logTwoTaylor
#print axioms Stage49.logThreeTaylor
#print axioms Stage49.coefficientRational
#print axioms Stage49.logArgumentBound
#print axioms Stage49.capFromTangent
#print axioms Stage49.productMinimum
#print axioms Stage49.closeByProduct
