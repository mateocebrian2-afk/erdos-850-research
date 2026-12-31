import Std

namespace Stage45

/-- The projective determinant coordinate is equivariant under an exact
    representative lift. The two W's are the omitted multiples of m. -/
theorem reuseDet (R S R' S' a c lam m W V : Int)
    (hR : R' = lam*R+m*W) (hS : S' = lam*S+m*V) :
    R'*c-S'*a = lam*(R*c-S*a)+m*(W*c-V*a) := by
  rw [hR,hS]
  simp only [Int.add_mul, Int.mul_sub, Int.mul_assoc]
  omega

/-- The old and new projected determinant residues therefore differ only
    by multiplication by the representative's scalar. -/
theorem reuseResidue (R S R' S' a c lam m W V : Int)
    (hR : R' = lam*R+m*W) (hS : S' = lam*S+m*V) :
    (R'*c-S'*a)%m = (lam*(R*c-S*a))%m := by
  rw [reuseDet R S R' S' a c lam m W V hR hS]
  simp [Int.add_emod, Int.mul_emod]

/-- A local solution of the power equation supplies a linear equation
    in discrete logarithms. If g divides R and the group order, this
    identity proves divisibility of S*i+w by g. -/
theorem localCoset (g R L S w i y k r n : Int)
    (hR : R=g*r) (hL : L=g*n) (h : R*y = w+S*i+L*k) :
    w+S*i = g*(r*y-n*k) := by
  rw [hR,hL] at h
  simp only [Int.mul_assoc] at h
  simp only [Int.mul_sub]
  omega

/-- Bézout coefficients identify the scalar between two projectively
    equal representatives. -/
theorem scalarLift (R S R' S' x y m K : Int)
    (hbez : x*R+y*S=1) (hproj : R'*S-S'*R=m*K) :
    R' = (x*R'+y*S')*R+m*(y*K) ∧
    S' = (x*R'+y*S')*S-m*(x*K) := by
  constructor
  · grind
  · grind

/-- Inverting S modulo g turns that congruence into a single coset. -/
theorem cosetInverse (w S i g k inv h : Int)
    (hc : w+S*i=g*k) (hi : inv*S=1+g*h) :
    i = -(inv*w)+g*(inv*k-h*i) := by
  grind

end Stage45
#print axioms Stage45.reuseDet
#print axioms Stage45.reuseResidue
#print axioms Stage45.localCoset

#print axioms Stage45.scalarLift

#print axioms Stage45.cosetInverse
