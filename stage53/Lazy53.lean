import HybridSound52
namespace Stage52
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Query only the reached prime tests, rather than constructing a list
    of all modular keys before the first short-circuiting query. -/
def memoKeys (f : Key → Bool) : (ts : List (Nat × Nat)) → (j e : Nat) →
    (m : Memo f) → Result f ((keys ts j e).all f)
  | [],_,_,m => ⟨(true,m),rfl⟩
  | (id,L)::ts,j,e,m =>
    let k : Key := (id,j%L,e%L)
    let r := query f k m
    if h : r.val.1=true then
      let q := memoKeys f ts j e r.val.2
      ⟨q.val,by
        have h1 : f k=true := r.property.symm.trans h
        simpa [keys,List.all_cons,k,h1] using q.property⟩
    else
      ⟨(false,r.val.2),by
        have hb : r.val.1=false := by cases he : r.val.1 <;> simp_all
        have h1 : f k=false := r.property.symm.trans hb
        simp [keys,List.all_cons,k,h1]⟩

def lazyWalk (c : Case) (Ereq : Nat) (f : Key → Bool) :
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
                let t := memoKeys f ts J E cache
                if ht : t.val.1=true then
                  let r := lazyWalk c Ereq f rest n J E t.val.2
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

def excludedLazy (r : RawPlan) (Ereq : Nat) (c : Case) : Bool :=
  let (ts,ps) := prepareHybrid c r
  let f := evaluate c ts
  validCase c && !(lazyWalk c Ereq f ps 1 0 0 (empty f)).val.1

theorem lazyWalkCorrect (c : Case) (Ereq : Nat) (f : Key → Bool)
    (ps : Plan) (m j e : Nat) (cache : Memo f) :
    (lazyWalk c Ereq f ps m j e cache).val.1=walk c Ereq f ps m j e :=
  (lazyWalk c Ereq f ps m j e cache).property


theorem excludedLazySound (r : RawPlan) (Ereq : Nat) (c : Case)
    (hex : excludedLazy r Ereq c=true) (J E : Nat) :
    let prep := prepareHybrid c r
    ¬Compatible c Ereq (evaluate c prep.1) prep.2 1 J E := by
  dsimp only
  intro hc
  have H := walkComplete c Ereq (evaluate c (prepareHybrid c r).1) (prepareHybrid c r).2 1 J E (by decide) hc
  simp only [Nat.mod_one] at H
  have H' := lazyWalkCorrect c Ereq (evaluate c (prepareHybrid c r).1) (prepareHybrid c r).2 1 0 0
    (empty (evaluate c (prepareHybrid c r).1))
  unfold excludedLazy at hex
  simp only [H',H,Bool.not_true,Bool.and_false] at hex
  contradiction

theorem excludedLazyEq (r : RawPlan) (Ereq : Nat) (c : Case) :
    excludedLazy r Ereq c = excludedMemo r Ereq c := by
  unfold excludedLazy excludedMemo
  cases h : prepareHybrid c r with
  | mk ts ps =>
    simp only
    rw [lazyWalkCorrect,memoWalkCorrect]

end Stage52
#print axioms Stage52.lazyWalkCorrect
#print axioms Stage52.excludedLazySound
#print axioms Stage52.excludedLazyEq
