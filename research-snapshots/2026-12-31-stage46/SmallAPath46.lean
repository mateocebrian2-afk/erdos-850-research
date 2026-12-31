import Std
namespace Stage46Small
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def mpow (l x n : Nat) : Nat :=
  if n=0 then 1%l else
    let r := mpow l x (n/2)
    if n%2=0 then (r*r)%l else ((r*r)%l*(x%l))%l
termination_by n
decreasing_by omega
abbrev Plan := List (Nat × List (Nat × Nat))
def plan : Plan := [(8,[]),(13,[(53,2)]),(11,[(23,5),(89,3)]),(3,[(13,2),(67,2),(79,3),(157,5),(313,10),(859,2),(3433,5)]),(5,[(11,2),(331,3),(521,3),(661,2),(1321,13),(2861,2),(8581,6)]),(7,[(463,3),(547,2),(911,17),(1093,5),(2003,5),(2311,3),(2731,3),(4621,2),(6007,3),(8009,3),(9241,13),(20021,3)]),(3,[(19,2),(199,3),(397,5),(937,5),(991,6),(1171,2),(2341,7),(8191,17),(25741,6),(36037,2)]),(3,[(541,2),(2377,5),(2971,10),(3511,7),(4159,3),(7723,3),(9829,10),(16633,15)]),(2,[(881,3),(1873,10),(3121,7),(3697,5),(20593,5)]),(2,[(353,3),(1249,7),(2081,3),(3169,7),(13729,23),(14561,6)])]
structure Table where
  l : Nat
  xs : List (Nat × Nat)
  R : Nat
-- Each x is in the image 2^a times the R-th powers, using a local generator.
def table (R S u a l gen : Nat) : Table :=
  let L := l-1
  let x0 := mpow l 2 a
  let step := mpow l gen R
  let N := L/(Nat.gcd L R)
  let xs := (List.range N).filterMap fun i =>
    let x := x0*(mpow l step i)%l
    if x=0 || x=l-1 then none else some (mpow l x S,mpow l (x+1) u)
  ⟨l,xs,R⟩
def ok (T : Table) (j e : Nat) : Bool :=
  let w := mpow T.l 2 (j%(T.l-1))
  let v := mpow T.l 3 (e%(T.l-1))
  T.xs.any fun (xs,wp) =>
    let y := (v*wp+T.l-1)%T.l
    y != 0 && mpow T.l y (T.R%(T.l-1)) == w*xs%T.l
abbrev Prepared := List (Nat × List Table)
def prepare (R S u a : Nat) : Prepared := plan.map fun (k,ls) => (k,ls.map fun (l,g) => table R S u a l g)
def fixed (R S u a n j e : Nat) : Bool :=
  let e0 := if a==11 then (if u==5 then 11776 else 23040) else (if u==5 then 47104 else 92160)
  let per := if a==11 then 32768 else 131072
  (j+S*a)%(n.gcd R)==0 && j.gcd (n.gcd R)==1 && j.gcd (n.gcd S)==1 && e%(n.gcd per)==e0%(n.gcd per) && e.gcd (n.gcd u)==1
def walk (R S u a : Nat) : Prepared → Nat → Nat → Nat → Bool
| [],_,_,_ => true
| (k,ls)::rest,m,j,e =>
  let n := m*k
  (List.range k).any fun i => (List.range k).any fun z =>
    let J := j+i*m
    let E := e+z*m
    fixed R S u a n J E && ls.all (fun l => ok l J E) && walk R S u a rest n J E
def survives (R S u a : Nat) : Bool := walk R S u a (prepare R S u a) 1 0 0
-- Each case is (R,S,u,a). All have a unit residue a modulo R.
def cases : List (Nat × Nat × Nat × Nat) := [
  (393120,79,5,11),
  (393120,19,5,11),
  (332640,29,5,13),
  (332640,37,5,13),
  (332640,19,5,13),
  (786240,11,5,11),
  (786240,19,5,11),
  (786240,71,5,11),
  (665280,1,5,13),
  (665280,31,5,13),
  (665280,61,5,13),
  (262080,121,7,11),
  (393120,29,7,11),
  (332640,1,7,13),
  (332640,61,7,13),
  (332640,17,7,13),
  (332640,103,7,13),
  (786240,17,7,11),
  (786240,47,7,11),
  (665280,13,7,13),
  (665280,17,7,13),
  (665280,47,7,13),
  (665280,103,7,13),
  (393120,47,5,11),
  (393120,71,5,11),
  (332640,59,5,13),
  (332640,41,5,13),
  (332640,23,5,13),
  (786240,37,5,11),
  (786240,1,5,11),
  (786240,31,5,11),
  (665280,29,5,13),
  (665280,59,5,13),
  (665280,37,5,13),
  (393120,79,7,11),
  (393120,37,7,11),
  (332640,31,7,13),
  (332640,13,7,13),
  (332640,47,7,13),
  (786240,79,7,11),
  (786240,43,7,11),
  (786240,29,7,11),
  (665280,41,7,13),
  (665280,19,7,13),
  (665280,23,7,13),
  (393120,43,5,11),
  (393120,1,5,11),
  (332640,31,5,13),
  (332640,13,5,13),
  (332640,47,5,13),
  (786240,79,5,11),
  (786240,43,5,11),
  (786240,29,5,11),
  (665280,41,5,13),
  (665280,19,5,13),
  (665280,23,5,13),
  (262080,59,7,11),
  (393120,11,7,11),
  (332640,29,7,13),
  (332640,37,7,13),
  (332640,19,7,13),
  (786240,11,7,11),
  (786240,19,7,11),
  (786240,71,7,11),
  (665280,1,7,13),
  (665280,31,7,13),
  (665280,61,7,13),
  (262080,121,5,11),
  (393120,11,5,11),
  (332640,1,5,13),
  (332640,61,5,13),
  (332640,17,5,13),
  (332640,103,5,13),
  (786240,17,5,11),
  (786240,47,5,11),
  (665280,13,5,13),
  (665280,17,5,13),
  (665280,47,5,13),
  (665280,103,5,13),
  (393120,17,7,11),
  (393120,1,7,11),
  (332640,59,7,13),
  (332640,41,7,13),
  (332640,23,7,13),
  (786240,37,7,11),
  (786240,1,7,11),
  (786240,31,7,11),
  (665280,29,7,13),
  (665280,59,7,13),
  (665280,37,7,13)
]
-- Check that each listed modulus is prime and that its period divides the running modulus.
def primeTrial (l : Nat) : Bool := l>1 && (List.range l).all (fun d => d<2 || d*d>l || l % d != 0)
def validPlan : Plan → Nat → Bool
| [],m => m==4324320
| (k,ls)::rest,m => k>0 && ls.all (fun (l,_) => l>3 && l<100000000 && primeTrial l && (m*k)%(l-1)==0) && validPlan rest (m*k)
theorem planValid : validPlan plan 1=true := by native_decide

/-- An abstract path of true successive residue checks is necessarily found
    by the exhaustive recursive digit enumerator. -/
def pathOK (R S u a J E : Nat) : Prepared → Nat → Prop
| [],_ => True
| (k,ls)::rest,m =>
  0<k ∧ fixed R S u a (m*k) (J%(m*k)) (E%(m*k))=true ∧
  ls.all (fun l => ok l (J%(m*k)) (E%(m*k)))=true ∧
  pathOK R S u a J E rest (m*k)

theorem digit {J m k : Nat} (hm : 0<m) (hk : 0<k) :
    ∃ i<k, J%(m*k)=J%m+i*m := by
  let r := J%(m*k)
  have hr : r<m*k := Nat.mod_lt _ (Nat.mul_pos hm hk)
  have hrr : r%m=J%m := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m k)
  refine ⟨r/m, (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm]),?_⟩
  rw [←hrr]
  exact (Nat.mod_add_div r m).symm.trans (by rw [Nat.mul_comm])

theorem walkSound {R S u a J E : Nat} (ps : Prepared) (m : Nat) (hm : 0<m)
   (h : pathOK R S u a J E ps m) : walk R S u a ps m (J%m) (E%m)=true := by
  induction ps generalizing m with
  | nil => rfl
  | cons st rest ih =>
    rcases st with ⟨k,ls⟩
    obtain ⟨hk,hgood,hlocal,hrest⟩ := h
    obtain ⟨i,hi,hij⟩ := digit (J:=J) hm hk
    obtain ⟨z,hz,hez⟩ := digit (J:=E) hm hk
    change ((List.range k).any fun i => (List.range k).any fun z =>
      fixed R S u a (m*k) (J%m+i*m) (E%m+z*m) &&
      ls.all (fun l => ok l (J%m+i*m) (E%m+z*m)) &&
      walk R S u a rest (m*k) (J%m+i*m) (E%m+z*m)) = true
    apply List.any_eq_true.mpr
    refine ⟨i,List.mem_range.mpr hi,List.any_eq_true.mpr ⟨z,List.mem_range.mpr hz,?_⟩⟩
    rw [←hij,←hez,hgood,hlocal,ih _ (Nat.mul_pos hm hk) hrest]
    rfl

end Stage46Small
#print axioms Stage46Small.planValid
#print axioms Stage46Small.digit
#print axioms Stage46Small.walkSound
