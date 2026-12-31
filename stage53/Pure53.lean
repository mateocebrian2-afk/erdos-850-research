import Fast53
namespace Stage52
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[inline] def denseEval (f : Key → Bool) (d : DenseLookup f) (k : Key) : Bool :=
  match d.run k with
  | none => f k
  | some b => b

theorem denseEvalEq (f : Key → Bool) (d : DenseLookup f) (k : Key) :
    denseEval f d k=f k := by
  unfold denseEval
  split
  · rfl
  · rename_i b h
    exact d.sound k b h

def pureKeys (f : Key → Bool) (d : DenseLookup f) (j e : Nat) :
    List (Nat × Nat) → Bool
  | [] => true
  | (id,L)::ts => denseEval f d (id,j%L,e%L) && pureKeys f d j e ts

theorem pureKeysEq (f : Key → Bool) (d : DenseLookup f) (j e : Nat) (ts : List (Nat × Nat)) :
    pureKeys f d j e ts = (keys ts j e).all f := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    rcases p with ⟨id,L⟩
    simp [pureKeys,denseEvalEq,keys,ih]

/-- Search without a mutable/hash cache; small periods use exact dense
    lookup and all other tests are computed only when reached. -/
def pureWalk (c : Case) (f : Key → Bool) (d : DenseLookup f) :
    Plan → Nat → Nat → Nat → Bool
  | [],_,_,_ => true
  | (k,ts)::rest,m,j,e =>
    let n := m*k
    let g := gcds c n
    let qs := activeQ c n
    anyBelow (fun i =>
      let J := j+i*m
      if J.gcd g.a != 1 || J.gcd g.s != 1 then false
      else anyBelow (fun z =>
        let E := e+z*m
        (preGood g J E && qs.all (qOK c n J E)) &&
        (pureKeys f d J E ts && pureWalk c f d rest n J E)) k) k

theorem pureWalkEq (c : Case) (f : Key → Bool) (d : DenseLookup f)
    (ps : Plan) (m j e : Nat) :
    pureWalk c f d ps m j e=walk c 64 f ps m j e := by
  induction ps generalizing m j e with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k,ts⟩
    unfold pureWalk walk
    dsimp only
    apply congrArg (fun h => anyBelow h k)
    funext i
    dsimp only [gcds]
    split <;> rename_i h
    · rfl
    · apply congrArg (fun h => anyBelow h k)
      funext z
      have he := preGoodQEq c (m*k) (j+i*m) (e+z*m)
      simp only [gcds] at he
      rw [he,pureKeysEq,ih]

def excludedPure (r : RawPlan) (cap : Nat) (c : Case) : Bool :=
  let (ts,ps) := prepareHybrid c r
  let f := evaluate c ts
  let d := makeDense f ts cap
  validCase c && !(pureWalk c f d ps 1 0 0)

theorem excludedPureEq (r : RawPlan) (cap : Nat) (c : Case) :
    excludedPure r cap c = excludedFast r cap c := by
  unfold excludedPure excludedFast
  cases h : prepareHybrid c r with
  | mk ts ps =>
    simp only
    rw [pureWalkEq,fastWalkCorrect]

theorem excludedPureSound (r : RawPlan) (cap : Nat) (c : Case)
    (hex : excludedPure r cap c=true) (J E : Nat) :
    let prep := prepareHybrid c r
    ¬Compatible c 64 (evaluate c prep.1) prep.2 1 J E := by
  rw [excludedPureEq] at hex
  exact excludedFastSound r cap c hex J E

end Stage52
#print axioms Stage52.denseEvalEq
#print axioms Stage52.pureKeysEq
#print axioms Stage52.pureWalkEq
#print axioms Stage52.excludedPureEq
#print axioms Stage52.excludedPureSound
