import Dense53
namespace Stage52
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

structure Gcds where
  a : Nat
  s : Nat
  e : Nat
  u : Nat

def gcds (c : Case) (n : Nat) : Gcds :=
  ⟨n.gcd c.A,n.gcd c.S,n.gcd 64,n.gcd c.u⟩

@[inline] def preGood (g : Gcds) (j e : Nat) : Bool :=
  j.gcd g.a==1 && j.gcd g.s==1 && e%g.e==0 && e.gcd g.u==1

theorem preGoodEq (c : Case) (n j e : Nat) :
    preGood (gcds c n) j e = good c n j e 64 := by
  simp [preGood,gcds,good]

def qList : List Nat := [5,7,11,13,17,19,23,29]

def qRelevant (c : Case) (n q : Nat) : Bool :=
    n%q==0 && n%(q-1)==0 && c.A%q != 0

def activeQ (c : Case) (n : Nat) : List Nat :=
    qList.filter (qRelevant c n)

theorem qDormant (c : Case) (n j e q : Nat)
    (hq : 1<q) (hg : good c n j e 64=true) (hd : qRelevant c n q=false) :
    qOK c n j e q=true := by
  by_cases hn : n%q=0
  · by_cases hm : n%(q-1)=0
    · have hA : c.A%q=0 := by
        unfold qRelevant at hd
        simp [hn,hm] at hd
        exact hd
      have hj : j%q ≠ 0 := by
        intro h
        have hgood := hg
        unfold good at hgood
        simp only [Bool.and_eq_true_iff,beq_iff_eq] at hgood
        have h1 := hgood.1.1.1.1
        have hdiv : q ∣ j.gcd (n.gcd c.A) :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hn) (Nat.dvd_of_mod_eq_zero hA))
        rw [h1] at hdiv
        have := Nat.le_of_dvd (by decide : 0<1) hdiv
        omega
      simp [qOK,hn,hm,hj]
    · simp [qOK,hm]
  · simp [qOK,hn]

theorem activeQEq (c : Case) (n j e : Nat) (hg : good c n j e 64=true) :
    (activeQ c n).all (qOK c n j e) = qAll c n j e := by
  have H : ∀ q ∈ qList, 1<q := by decide
  unfold activeQ qAll
  change (qList.filter (qRelevant c n)).all (qOK c n j e) = qList.all (qOK c n j e)
  generalize he : qList = qs at H
  clear he
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq := H q (by simp)
    have htail : ∀ r ∈ qs, 1<r := by intro r hr; exact H r (by simp [hr])
    cases hv : qRelevant c n q with
    | false =>
      simp only [List.filter_cons,hv,Bool.false_eq_true,if_false,List.all_cons,qDormant c n j e q hq hg hv,Bool.true_and,ih htail]
    | true =>
      simp only [List.filter_cons,hv,if_true,List.all_cons,ih htail]

theorem preGoodQEq (c : Case) (n j e : Nat) :
    (preGood (gcds c n) j e && (activeQ c n).all (qOK c n j e)) =
      (good c n j e 64 && qAll c n j e) := by
  rw [preGoodEq]
  cases h : good c n j e 64 with
  | false => rfl
  | true => rw [activeQEq c n j e h]

def fastWalk (c : Case) (f : Key → Bool) (d : DenseLookup f) :
    (ps : Plan) → (m j e : Nat) → Memo f → Result f (walk c 64 f ps m j e)
  | [],_,_,_,cache => ⟨(true,cache),rfl⟩
  | (k,ts)::rest,m,j,e,cache =>
    let n := m*k
    let g := gcds c n
    let qs := activeQ c n
    memoAny f
      (fun i =>
        let J := j+i*m
        if J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1 then false
        else anyBelow (fun z =>
          let E := e+z*m
          (good c n J E 64 && qAll c n J E) &&
          ((keys ts J E).all f && walk c 64 f rest n J E)) k)
      (fun i cache =>
        let J := j+i*m
        if h : (J.gcd g.a != 1 || J.gcd g.s != 1) = true then
          ⟨(false,cache),by
            have hh : ((j+i*m).gcd (n.gcd c.A) != 1 || (j+i*m).gcd (n.gcd c.S) != 1)=true := h
            change false = (if ((j+i*m).gcd (n.gcd c.A) != 1 || (j+i*m).gcd (n.gcd c.S) != 1)=true then false else _)
            rw [if_pos hh]⟩
        else
          have hr : (J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1)=false := by
            change ¬((J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1)=true) at h
            cases he : (J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1) <;> simp_all
          let r := memoAny f
            (fun z =>
              let E := e+z*m
              (good c n J E 64 && qAll c n J E) &&
              ((keys ts J E).all f && walk c 64 f rest n J E))
            (fun z cache =>
              let E := e+z*m
              if hfast : (preGood g J E && qs.all (qOK c n J E))=true then
                have hgood : (good c n J E 64 && qAll c n J E)=true := (preGoodQEq c n J E).symm.trans hfast
                let t := denseKeys f d ts J E cache
                if ht : t.val.1=true then
                  let r := fastWalk c f d rest n J E t.val.2
                  ⟨r.val,by
                    have hlocal : (keys ts J E).all f=true := t.property.symm.trans ht
                    change r.val.1 = ((good c n J E 64 && qAll c n J E) &&
                      ((keys ts J E).all f && walk c 64 f rest n J E))
                    rw [hgood,hlocal]
                    simpa using r.property⟩
                else
                  ⟨(false,t.val.2),by
                    have hf : t.val.1=false := by cases he : t.val.1 <;> simp_all
                    have hlocal : (keys ts J E).all f=false := t.property.symm.trans hf
                    change false = ((good c n J E 64 && qAll c n J E) &&
                      ((keys ts J E).all f && walk c 64 f rest n J E))
                    rw [hgood,hlocal]
                    rfl⟩
              else
                ⟨(false,cache),by
                  have hf : (good c n J E 64 && qAll c n J E)=false := by
                    rw [←preGoodQEq c n J E]
                    cases he : (preGood g J E && qs.all (qOK c n J E)) <;> simp_all
                  change false = ((good c n J E 64 && qAll c n J E) &&
                    ((keys ts J E).all f && walk c 64 f rest n J E))
                  rw [hf]
                  rfl⟩)
            k cache
          ⟨r.val,by
            have hh : ((j+i*m).gcd (n.gcd c.A) != 1 || (j+i*m).gcd (n.gcd c.S) != 1)=false := hr
            have hn : ¬(((j+i*m).gcd (n.gcd c.A) != 1 || (j+i*m).gcd (n.gcd c.S) != 1)=true) := by rw [hh]; decide
            change r.val.1 = (if ((j+i*m).gcd (n.gcd c.A) != 1 || (j+i*m).gcd (n.gcd c.S) != 1)=true then false else _)
            rw [if_neg hn]
            exact r.property⟩) k cache



def excludedFast (r : RawPlan) (cap : Nat) (c : Case) : Bool :=
  let (ts,ps) := prepareHybrid c r
  let f := evaluate c ts
  let d := makeDense f ts cap
  validCase c && !(fastWalk c f d ps 1 0 0 (empty f)).val.1

theorem fastWalkCorrect (c : Case) (f : Key → Bool) (d : DenseLookup f)
    (ps : Plan) (m j e : Nat) (cache : Memo f) :
    (fastWalk c f d ps m j e cache).val.1=walk c 64 f ps m j e :=
  (fastWalk c f d ps m j e cache).property

theorem excludedFastEq (r : RawPlan) (cap : Nat) (c : Case) :
    excludedFast r cap c = excludedDense r 64 cap c := by
  unfold excludedFast excludedDense
  cases h : prepareHybrid c r with
  | mk ts ps =>
    simp only
    rw [fastWalkCorrect,denseWalkCorrect]

theorem excludedFastSound (r : RawPlan) (cap : Nat) (c : Case)
    (hex : excludedFast r cap c=true) (J E : Nat) :
    let prep := prepareHybrid c r
    ¬Compatible c 64 (evaluate c prep.1) prep.2 1 J E := by
  rw [excludedFastEq] at hex
  exact excludedDenseSound r 64 cap c hex J E

end Stage52
#print axioms Stage52.preGoodEq
#print axioms Stage52.qDormant
#print axioms Stage52.activeQEq
#print axioms Stage52.preGoodQEq
#print axioms Stage52.fastWalkCorrect
#print axioms Stage52.excludedFastEq
#print axioms Stage52.excludedFastSound
