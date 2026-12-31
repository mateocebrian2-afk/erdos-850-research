import Registry55
namespace Stage55
open Stage51 Stage52 Stage54
set_option maxHeartbeats 0

def rawOK55 (raw : Raw) (n : Nat) : Prop :=
  match raw with
  | .small F => FieldOK55 F n
  | .large l g => RootOK55 l g n

def rawPlanOK55 (rs : RawPlan) (m M : Nat) : Prop :=
  match rs with
  | [] => True
  | (k,ls)::rest => 0<k ∧ m*k∣M ∧ (∀ raw∈ls, rawOK55 raw (m*k)) ∧ rawPlanOK55 rest (m*k) M

def extend55 (a b : Array Test) : Prop :=
  ∀ (i : Nat) (t : Test), a[i]?=some t → b[i]?=some t

theorem extendRefl55 (a : Array Test) : extend55 a a := fun _ _ h => h
theorem extendTrans55 {a b d : Array Test} (h : extend55 a b) (h' : extend55 b d) : extend55 a d :=
  fun i t ht => h' i t (h i t ht)
theorem extendPush55 (a : Array Test) (t : Test) : extend55 a (a.push t) := by
  intro i x hx
  obtain ⟨hi,_⟩ := Array.getElem?_eq_some_iff.mp hx
  rw [Array.getElem?_push,if_neg (by omega)]
  exact hx

def addGroup55 (c : Case) : List Raw → Array Test → Array (Nat×Nat) → Array Test × Array (Nat×Nat)
  | [],ts,ids => (ts,ids)
  | raw::rs,ts,ids =>
    let t := makeTest c raw
    addGroup55 c rs (ts.push t) (ids.push (ts.size,testPeriod t))

theorem entryMono55 (c : Case) (ts us : Array Test) (n : Nat) (pair : Nat×Nat)
    (h : extend55 ts us) (he : HybridEntryOK55 c ts n pair) :
    HybridEntryOK55 c us n pair := by
  rcases he with ⟨F,hF,hL,hOK⟩|⟨l,g,hT,hL,hOK⟩
  · exact Or.inl ⟨F,h _ _ hF,hL,hOK⟩
  · exact Or.inr ⟨l,g,h _ _ hT,hL,hOK⟩

theorem groupValid55 (c : Case) (rs : List Raw) (ts : Array Test) (ids : Array (Nat×Nat)) (n : Nat)
    (hids : ∀ p∈ids.toList, HybridEntryOK55 c ts n p)
    (hr : ∀ r∈rs, rawOK55 r n) :
    extend55 ts (addGroup55 c rs ts ids).1 ∧
    (∀ p∈(addGroup55 c rs ts ids).2.toList, HybridEntryOK55 c (addGroup55 c rs ts ids).1 n p) := by
  induction rs generalizing ts ids with
  | nil => exact ⟨extendRefl55 ts,hids⟩
  | cons r rs ih =>
    let t := makeTest c r
    have hex := extendPush55 ts t
    have hi : ∀ p∈(ids.push (ts.size,testPeriod t)).toList, HybridEntryOK55 c (ts.push t) n p := by
      intro p hp
      rw [Array.toList_push,List.mem_append,List.mem_singleton] at hp
      rcases hp with hp|rfl
      · exact entryMono55 c ts (ts.push t) n p hex (hids p hp)
      · have hv := hr r (by simp)
        cases r with
        | small F =>
          exact Or.inl ⟨F,Array.getElem?_push_eq,rfl,hv⟩
        | large l g =>
          exact Or.inr ⟨l,g,Array.getElem?_push_eq,rfl,hv⟩
    obtain ⟨he,hv⟩ := ih (ts.push t) (ids.push (ts.size,testPeriod t)) hi (fun r hr' => hr r (by simp [hr']))
    exact ⟨extendTrans55 hex he,hv⟩

def prepareAux55 (c : Case) : RawPlan → Array Test → Array Test × Plan
  | [],ts => (ts,[])
  | (k,rs)::ps,ts =>
    let G := addGroup55 c rs ts #[]
    let P := prepareAux55 c ps G.1
    (P.1,(k,G.2.toList)::P.2)

theorem prepareAuxValid55 (c : Case) (rs : RawPlan) (ts : Array Test) (m M : Nat)
    (h : rawPlanOK55 rs m M) :
    extend55 ts (prepareAux55 c rs ts).1 ∧
    HybridPlanOK55 c (prepareAux55 c rs ts).1 (prepareAux55 c rs ts).2 m M := by
  induction rs generalizing ts m with
  | nil => exact ⟨extendRefl55 ts,trivial⟩
  | cons p rest ih =>
    rcases p with ⟨k,ls⟩
    rcases h with ⟨hk,hn,hl,hr⟩
    let G := addGroup55 c ls ts #[]
    obtain ⟨hg,hids⟩ := groupValid55 c ls ts #[] (m*k) (by simp) hl
    obtain ⟨he,hv⟩ := ih G.1 (m*k) hr
    refine ⟨extendTrans55 hg he,hk,hn,?_,hv⟩
    intro p hp
    exact entryMono55 c G.1 (prepareAux55 c rest G.1).1 (m*k) p he (hids p hp)

def stepGroup55 (c : Case) (raw : Raw) (a : MProd (Array (Nat×Nat)) (Array Test)) :
    Id (ForInStep (MProd (Array (Nat×Nat)) (Array Test))) :=
  let t := makeTest c raw
  pure (.yield ⟨a.fst.push (a.snd.size,testPeriod t),a.snd.push t⟩)

theorem forGroup55 (c : Case) (rs : List Raw) (ts : Array Test) (ids : Array (Nat×Nat)) :
    (forIn rs (⟨ids,ts⟩ : MProd _ _) (stepGroup55 c) : Id _) = ⟨(addGroup55 c rs ts ids).2,(addGroup55 c rs ts ids).1⟩ := by
  induction rs generalizing ts ids with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forIn_cons]
    simp only [stepGroup55,pure_bind,addGroup55]
    exact ih _ _

def stepOuter55 (c : Case) (p : Nat × List Raw)
    (a : MProd (Array (Nat×List (Nat×Nat))) (Array Test)) :
    Id (ForInStep (MProd (Array (Nat×List (Nat×Nat))) (Array Test))) := do
  let r ← forIn p.2 ⟨#[],a.snd⟩ (stepGroup55 c)
  pure (.yield ⟨a.fst.push (p.1,r.fst.toList),r.snd⟩)

theorem forOuter55 (c : Case) (r : RawPlan) (ts : Array Test)
    (ps : Array (Nat×List (Nat×Nat))) :
    let P := prepareAux55 c r ts
    let x := (forIn r ⟨ps,ts⟩ (stepOuter55 c) : Id _).run
    x.snd=P.1 ∧ x.fst.toList=ps.toList++P.2 := by
  induction r generalizing ts ps with
  | nil => simp [List.forIn_nil,prepareAux55]
  | cons p rest ih =>
    rcases p with ⟨k,ls⟩
    simp only [List.forIn_cons,stepOuter55,forGroup55,pure_bind,prepareAux55]
    have H := ih (addGroup55 c ls ts #[]).1 (ps.push (k,(addGroup55 c ls ts #[]).2.toList))
    simpa only [Array.toList_push,List.append_assoc,List.singleton_append] using H

def origGroup55 (c : Case) (raw : Raw) (r : MProd (Array (Nat×Nat)) (Array Test)) :
    Id (ForInStep (MProd (Array (Nat×Nat)) (Array Test))) :=
  have ids := r.fst
  have ts := r.snd
  have t := makeTest c raw
  have ids := ids.push (ts.size,testPeriod t)
  have ts := ts.push t
  do
    pure PUnit.unit
    pure (.yield ⟨ids,ts⟩)

def origOuter55 (c : Case) (p : Nat × List Raw)
    (r : MProd (Array (Nat×List (Nat×Nat))) (Array Test)) :
    Id (ForInStep (MProd (Array (Nat×List (Nat×Nat))) (Array Test))) :=
  match p with
  | (k,ls) =>
    have plan := r.fst
    have ts := r.snd
    have ids := #[]
    do
      let r ← forIn ls ⟨ids,ts⟩ (origGroup55 c)
      match r with
      | ⟨ids,ts⟩ =>
        have plan := plan.push (k,ids.toList)
        do
          pure PUnit.unit
          pure (.yield ⟨plan,ts⟩)

theorem origGroupEq55 (c : Case) : origGroup55 c=stepGroup55 c := by
  funext r a
  rfl

theorem origOuterEq55 (c : Case) : origOuter55 c=stepOuter55 c := by
  funext p a
  rcases p with ⟨k,ls⟩
  rcases a with ⟨ps,ts⟩
  unfold origOuter55 stepOuter55
  rw [origGroupEq55]
  rfl

theorem prepareEquals55 (c : Case) (r : RawPlan) :
    prepareHybrid c r=prepareAux55 c r #[] := by
  have H := forOuter55 c r #[] #[]
  have hh : prepareHybrid c r =
    (do
      let a ← forIn r ⟨#[],#[]⟩ (origOuter55 c)
      match a with
      | ⟨ps,ts⟩ => pure (ts,ps.toList) : Id _).run := by
      unfold prepareHybrid origOuter55 origGroup55
      rfl
  rw [hh,origOuterEq55]
  exact Prod.ext H.1 (by simpa using H.2)

theorem preparedValid55 (c : Case) (r : RawPlan) (m M : Nat)
    (h : rawPlanOK55 r m M) :
    HybridPlanOK55 c (prepareHybrid c r).1 (prepareHybrid c r).2 m M := by
  rw [prepareEquals55]
  exact (prepareAuxValid55 c r #[] m M h).2

end Stage55
#print axioms Stage55.prepareEquals55
#print axioms Stage55.preparedValid55
