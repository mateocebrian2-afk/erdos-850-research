import Parent51
namespace Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

structure Lift where
  child : Case
  parentA : Nat
  parentS : Nat
  m : Nat
  k : Nat
  lam : Nat
  pairs : List (Nat × Nat)

def validLift (t : Lift) : Bool :=
  t.m>0 && t.k>0 && t.lam.gcd t.m==1 &&
  t.lam*t.parentA%t.m==t.child.A%t.m &&
  t.lam*t.parentS%t.m==t.child.S%t.m &&
  validCase t.child

def liftSurvives (ls : List (Nat × Nat)) (t : Lift) : Bool :=
  let n := t.m*t.k
  let c := t.child
  let ds := ls.map fun (l,g) => makeDirect c l g
  t.pairs.any fun (j,e) =>
    let j0 := t.lam*j%t.m
    anyBelow (fun i =>
      anyBelow (fun h =>
        let J := j0+i*t.m
        let E := e+h*t.m
        good c n J E 64 && qAll c n J E &&
        ds.all (fun d => directOK c d J E)) t.k) t.k

def liftExcluded (ls : List (Nat × Nat)) (t : Lift) : Bool :=
  validLift t && !liftSurvives ls t

/-- Completeness of the lift, assuming the transported parent residue belongs
    to the certified parent list and the new local predicates hold. -/
theorem liftComplete (ls : List (Nat × Nat)) (t : Lift) (j e J E : Nat)
    (hm : 0<t.m) (hk : 0<t.k)
    (hp : (j,e)∈t.pairs)
    (hJ : J%t.m=t.lam*j%t.m) (hE : E%t.m=e)
    (hg : good t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k)) 64=true)
    (hq : qAll t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k))=true)
    (hl : (ls.map (fun (l,g) => makeDirect t.child l g)).all
      (fun d => directOK t.child d (J%(t.m*t.k)) (E%(t.m*t.k)))=true) :
    liftSurvives ls t=true := by
  obtain ⟨i,hi,hi'⟩ := digitComplete t.m t.k J hm hk
  obtain ⟨z,hz,hz'⟩ := digitComplete t.m t.k E hm hk
  rw [hJ] at hi'
  rw [hE] at hz'
  unfold liftSurvives
  apply List.any_eq_true.mpr
  refine ⟨(j,e),hp,?_⟩
  apply anyBelowWitness _ t.k i hi
  apply anyBelowWitness _ t.k z hz
  rw [hi',hz']
  simp [hg,hq,hl]

theorem excludedLiftNoCompatible (ls : List (Nat × Nat)) (t : Lift)
    (hex : liftExcluded ls t=true)
    (j e J E : Nat) (hm : 0<t.m) (hk : 0<t.k)
    (hp : (j,e)∈t.pairs)
    (hJ : J%t.m=t.lam*j%t.m) (hE : E%t.m=e)
    (hg : good t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k)) 64=true)
    (hq : qAll t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k))=true)
    (hl : (ls.map (fun (l,g) => makeDirect t.child l g)).all
      (fun d => directOK t.child d (J%(t.m*t.k)) (E%(t.m*t.k)))=true) : False := by
  have H := liftComplete ls t j e J E hm hk hp hJ hE hg hq hl
  simp [liftExcluded,H] at hex

end Stage51
#print axioms Stage51.liftComplete
#print axioms Stage51.excludedLiftNoCompatible
