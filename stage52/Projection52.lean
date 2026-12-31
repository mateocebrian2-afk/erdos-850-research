import Std
namespace Stage52

/-- Reprojection from a period M to any divisor n. -/
theorem gcdProjection (B M n : Nat) (hn : n∣M) :
    Nat.gcd (Nat.gcd B M) n=Nat.gcd B n := by
  rw [Nat.gcd_assoc,Nat.gcd_eq_right_iff_dvd.mpr hn]

/-- Primitive projective representatives with equal slopes modulo n differ
    by a unit scalar modulo n.  The integer witness is explicit. -/
theorem scaledRep (A S Ap Sp n K x y xp yp : Int)
    (hbez : x*A+y*S=1) (hbez' : xp*Ap+yp*Sp=1)
    (hdet : A*Sp-S*Ap=n*K) :
    let lam := x*Ap+y*Sp
    Ap=lam*A-n*y*K ∧ Sp=lam*S+n*x*K ∧
    ∃ U V : Int, lam*U+n*V=1 := by
  dsimp
  have hA : Ap=(x*Ap+y*Sp)*A-n*y*K := by grind
  have hS : Sp=(x*Ap+y*Sp)*S+n*x*K := by grind
  refine ⟨hA,hS,xp*A+yp*S,K*(-xp*y+yp*x),?_⟩
  grind

/-- The projective relation for the actual normalized exponents transports
    to the reduced representative. -/
theorem transportSlope (B D A S Ap Sp n K x y U : Int)
    (hbez : x*A+y*S=1) (hdet : A*Sp-S*Ap=n*K)
    (hrel : B*S-D*A=n*U) :
    ∃ V : Int, B*Sp-D*Ap=n*V := by
  let lam := x*Ap+y*Sp
  refine ⟨lam*U+K*(x*B+y*D),?_⟩
  dsimp [lam]
  grind

theorem transportDet (A S Ap Sp n K x y a c : Int)
    (hbez : x*A+y*S=1) (hdet : A*Sp-S*Ap=n*K) :
    let lam := x*Ap+y*Sp
    Ap*c-Sp*a=lam*(A*c-S*a)-n*K*(y*c+x*a) := by
  dsimp
  grind

structure Chart where
  u : Nat
  M : Nat
  A : Nat
  z : Nat
  S : Nat
  deriving BEq, Repr

def validChart (c : Chart) : Bool :=
  c.A>0 && c.M%c.A==0 && c.S.gcd c.A==1 &&
  c.z<c.M/c.A && c.S%(c.M/c.A)==c.z

def validProjection (p q : Chart) : Bool :=
  validChart p && validChart q && p.u==q.u && p.M%q.M==0 &&
  q.A==Nat.gcd p.A q.M &&
  p.A*q.S%q.M==q.A*p.S%q.M

end Stage52
#print axioms Stage52.gcdProjection
#print axioms Stage52.scaledRep
#print axioms Stage52.transportSlope
#print axioms Stage52.transportDet
