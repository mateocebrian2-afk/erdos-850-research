import Cache52
import Parent51
namespace Stage52
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def memoAnd (f : Key → Bool) (a b : Bool)
    (left : Memo f → Result f a) (right : Memo f → Result f b)
    (m : Memo f) : Result f (a&&b) :=
  let r := left m
  if h : r.val.1=true then
    let s := right r.val.2
    ⟨s.val,by
      have ha : a=true := r.property.symm.trans h
      simpa [ha] using s.property⟩
  else
    ⟨(false,r.val.2),by
      have hb : r.val.1=false := by cases he : r.val.1 <;> simp_all
      have ha : a=false := r.property.symm.trans hb
      simp [ha]⟩

def literal (f : Key → Bool) (b : Bool) (m : Memo f) : Result f b := ⟨(b,m),rfl⟩

inductive Raw where
  | small : Field → Raw
  | large : Nat → Nat → Raw

def makeRaw (p : Nat × Nat) : Raw :=
  if p.1≤100000 then .small (makeField p.1 p.2) else .large p.1 p.2

inductive Test where
  | small : Item → Test
  | large : Direct → Test

def makeTest (c : Case) : Raw → Test
  | .small F => .small (item c F)
  | .large l g => .large (makeDirect c l g)

def testPeriod : Test → Nat
  | .small t => t.L
  | .large t => t.l-1

def testOK (c : Case) : Test → Nat → Nat → Bool
  | .small t,j,e => localOK t c.u j e
  | .large t,j,e => directOK c t j e

abbrev RawPlan := List (Nat × List Raw)
abbrev Plan := List (Nat × List (Nat × Nat))

def buildRaw (s : Specs) : RawPlan := s.map fun (k,ls) => (k,ls.map makeRaw)

def prepareHybrid (c : Case) (r : RawPlan) : Array Test × Plan := Id.run do
  let mut ts : Array Test := #[]
  let mut plan : Array (Nat × List (Nat × Nat)) := #[]
  for (k,ls) in r do
    let mut ids : Array (Nat × Nat) := #[]
    for raw in ls do
      let t := makeTest c raw
      ids := ids.push (ts.size,testPeriod t)
      ts := ts.push t
    plan := plan.push (k,ids.toList)
  return (ts,plan.toList)

@[inline] def evaluate (c : Case) (ts : Array Test) (key : Key) : Bool :=
  match ts[key.1]? with
  | none => true
  | some t => testOK c t key.2.1 key.2.2

def keys (ts : List (Nat × Nat)) (j e : Nat) : List Key :=
  ts.map fun (id,L) => (id,j%L,e%L)

def walk (c : Case) (Ereq : Nat) (f : Key → Bool) :
    Plan → Nat → Nat → Nat → Bool
  | [],_,_,_ => true
  | (k,ts)::rest,m,j,e =>
    let n := m*k
    anyBelow (fun i =>
      let J := j+i*m
      if J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1 then false
      else anyBelow (fun z =>
        let E := e+z*m
        (good c n J E Ereq && qAll c n J E) &&
        ((keys ts J E).all f && walk c Ereq f rest n J E)) k) k

/-- Proof-carrying cache, exact same mathematical Boolean tree. -/
def memoWalk (c : Case) (Ereq : Nat) (f : Key → Bool) :
    (ps : Plan) → (m j e : Nat) → Memo f → Result f (walk c Ereq f ps m j e)
  | [],_,_,_,cache => ⟨(true,cache),rfl⟩
  | (k,ts)::rest,m,j,e,cache =>
    let n := m*k
    memoAny f
      (fun i =>
        let J := j+i*m
        if J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1 then false
        else anyBelow (fun z =>
          let E := e+z*m
          (good c n J E Ereq && qAll c n J E) &&
          ((keys ts J E).all f && walk c Ereq f rest n J E)) k)
      (fun i cache =>
        let J := j+i*m
        if h : (J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1) = true then
          ⟨(false,cache),by
            have hh : ((j+i*m).gcd (n.gcd c.A) != 1 || (j+i*m).gcd (n.gcd c.S) != 1)=true := h
            change false = (if ((j+i*m).gcd (n.gcd c.A) != 1 || (j+i*m).gcd (n.gcd c.S) != 1)=true then false else _)
            rw [if_pos hh]⟩
        else
          have hr : (J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1)=false := by
            cases he : (J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1) <;> simp_all
          let r := memoAny f
            (fun z =>
              let E := e+z*m
              (good c n J E Ereq && qAll c n J E) &&
              ((keys ts J E).all f && walk c Ereq f rest n J E))
            (fun z cache =>
              let E := e+z*m
              if hgood : (good c n J E Ereq && qAll c n J E)=true then
                let t := memoAll f (keys ts J E) cache
                if ht : t.val.1=true then
                  let r := memoWalk c Ereq f rest n J E t.val.2
                  ⟨r.val,by
                    have hlocal : (keys ts J E).all f=true := t.property.symm.trans ht
                    change r.val.1 = ((good c n J E Ereq && qAll c n J E) &&
                      ((keys ts J E).all f && walk c Ereq f rest n J E))
                    rw [hgood,hlocal]
                    simpa using r.property⟩
                else
                  ⟨(false,t.val.2),by
                    have hf : t.val.1=false := by cases he : t.val.1 <;> simp_all
                    have hlocal : (keys ts J E).all f=false := t.property.symm.trans hf
                    change false = ((good c n J E Ereq && qAll c n J E) &&
                      ((keys ts J E).all f && walk c Ereq f rest n J E))
                    rw [hgood,hlocal]
                    rfl⟩
              else
                ⟨(false,cache),by
                  have hf : (good c n J E Ereq && qAll c n J E)=false := by
                    cases he : (good c n J E Ereq && qAll c n J E) <;> simp_all
                  change false = ((good c n J E Ereq && qAll c n J E) &&
                    ((keys ts J E).all f && walk c Ereq f rest n J E))
                  rw [hf]
                  rfl⟩)
            k cache
          ⟨r.val,by
            have hh : ((j+i*m).gcd (n.gcd c.A) != 1 || (j+i*m).gcd (n.gcd c.S) != 1)=false := hr
            have hn : ¬(((j+i*m).gcd (n.gcd c.A) != 1 || (j+i*m).gcd (n.gcd c.S) != 1)=true) := by rw [hh]; decide
            change r.val.1 = (if ((j+i*m).gcd (n.gcd c.A) != 1 || (j+i*m).gcd (n.gcd c.S) != 1)=true then false else _)
            rw [if_neg hn]
            exact r.property⟩) k cache

def excludedMemo (r : RawPlan) (Ereq : Nat) (c : Case) : Bool :=
  let (ts,ps) := prepareHybrid c r
  let f := evaluate c ts
  validCase c && !(memoWalk c Ereq f ps 1 0 0 (empty f)).val.1

theorem memoWalkCorrect (c : Case) (Ereq : Nat) (f : Key → Bool)
    (ps : Plan) (m j e : Nat) (cache : Memo f) :
    (memoWalk c Ereq f ps m j e cache).val.1=walk c Ereq f ps m j e :=
  (memoWalk c Ereq f ps m j e cache).property

end Stage52
#print axioms Stage52.memoWalkCorrect
