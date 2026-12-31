import Lazy53
namespace Stage52
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

structure DenseLookup (f : Key → Bool) where
  run : Key → Option Bool
  sound : ∀ k b, run k = some b → b = f k

def denseRows (f : Key → Bool) (id L : Nat) : Array (Array Bool) :=
  Array.ofFn (fun j : Fin L => Array.ofFn (fun e : Fin L => f (id,j.val,e.val)))

theorem denseRowsSound (f : Key → Bool) (id L j e : Nat) (b : Bool)
    (h : ((denseRows f id L)[j]?).bind (fun a => a[e]?) = some b) :
    b=f (id,j,e) := by
  by_cases hj : j < L
  · have hj' : j < (denseRows f id L).size := by simpa [denseRows] using hj
    rw [Array.getElem?_eq_getElem hj'] at h
    simp only [denseRows,Array.getElem_ofFn,Option.bind_some] at h
    by_cases he : e < L
    · have he' : e < (Array.ofFn (fun i : Fin L => f (id,j,i.val))).size := by simpa using he
      rw [Array.getElem?_eq_getElem he'] at h
      simp only [Array.getElem_ofFn,Option.some.injEq] at h
      exact h.symm
    · have he' : (Array.ofFn (fun i : Fin L => f (id,j,i.val))).size ≤ e := by simpa using Nat.le_of_not_gt he
      rw [Array.getElem?_eq_none he'] at h
      contradiction
  · have hj' : (denseRows f id L).size ≤ j := by simpa [denseRows] using Nat.le_of_not_gt hj
    rw [Array.getElem?_eq_none hj'] at h
    contradiction

def denseAt (f : Key → Bool) (id L : Nat) : DenseLookup f :=
  let rows := denseRows f id L
  ⟨fun k => if k.1=id then (rows[k.2.1]?).bind (fun a => a[k.2.2]?) else none, by
    intro k b h
    rcases k with ⟨i,j,e⟩
    by_cases hi : i=id
    · subst i
      change (if id=id then (rows[j]?).bind (fun a => a[e]?) else none) = some b at h
      rw [if_pos rfl] at h
      exact denseRowsSound f id L j e b h
    · have hn : (i,j,e).1 ≠ id := hi
      simp [hn] at h⟩

def makeDense (f : Key → Bool) (ts : Array Test) (cap : Nat) : DenseLookup f :=
  let ds := Array.ofFn (fun i : Fin ts.size =>
    let L := testPeriod ts[i]
    if L≤cap then some (denseAt f i.val L) else none)
  ⟨fun k => match ds[k.1]? with
    | some (some d) => d.run k
    | _ => none, by
      intro k b h
      dsimp only at h
      split at h
      · rename_i d hd
        exact d.sound k b h
      · contradiction⟩

def queryDense (f : Key → Bool) (d : DenseLookup f) (k : Key) (m : Memo f) : Result f (f k) :=
  match h : d.run k with
  | some b => ⟨(b,m),d.sound k b h⟩
  | none => query f k m

def denseKeys (f : Key → Bool) (d : DenseLookup f) : (ts : List (Nat × Nat)) → (j e : Nat) →
    (m : Memo f) → Result f ((keys ts j e).all f)
  | [],_,_,m => ⟨(true,m),rfl⟩
  | (id,L)::ts,j,e,m =>
    let k : Key := (id,j%L,e%L)
    let r := queryDense f d k m
    if h : r.val.1=true then
      let q := denseKeys f d ts j e r.val.2
      ⟨q.val,by
        have h1 : f k=true := r.property.symm.trans h
        simpa [keys,List.all_cons,k,h1] using q.property⟩
    else
      ⟨(false,r.val.2),by
        have hb : r.val.1=false := by cases he : r.val.1 <;> simp_all
        have h1 : f k=false := r.property.symm.trans hb
        simp [keys,List.all_cons,k,h1]⟩

def denseWalk (c : Case) (Ereq : Nat) (f : Key → Bool) (d : DenseLookup f) :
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
                let t := denseKeys f d ts J E cache
                if ht : t.val.1=true then
                  let r := denseWalk c Ereq f d rest n J E t.val.2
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


def excludedDense (r : RawPlan) (Ereq cap : Nat) (c : Case) : Bool :=
  let (ts,ps) := prepareHybrid c r
  let f := evaluate c ts
  let d := makeDense f ts cap
  validCase c && !(denseWalk c Ereq f d ps 1 0 0 (empty f)).val.1

theorem denseWalkCorrect (c : Case) (Ereq : Nat) (f : Key → Bool) (d : DenseLookup f)
    (ps : Plan) (m j e : Nat) (cache : Memo f) :
    (denseWalk c Ereq f d ps m j e cache).val.1=walk c Ereq f ps m j e :=
  (denseWalk c Ereq f d ps m j e cache).property

theorem excludedDenseEq (r : RawPlan) (Ereq cap : Nat) (c : Case) :
    excludedDense r Ereq cap c = excludedLazy r Ereq c := by
  unfold excludedDense excludedLazy
  cases h : prepareHybrid c r with
  | mk ts ps =>
    simp only
    rw [denseWalkCorrect,lazyWalkCorrect]

theorem excludedDenseSound (r : RawPlan) (Ereq cap : Nat) (c : Case)
    (hex : excludedDense r Ereq cap c=true) (J E : Nat) :
    let prep := prepareHybrid c r
    ¬Compatible c Ereq (evaluate c prep.1) prep.2 1 J E := by
  rw [excludedDenseEq] at hex
  exact excludedLazySound r Ereq c hex J E

end Stage52
#print axioms Stage52.denseRowsSound
#print axioms Stage52.denseWalkCorrect
#print axioms Stage52.excludedDenseEq
#print axioms Stage52.excludedDenseSound
