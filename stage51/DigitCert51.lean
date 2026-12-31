import Lift51
namespace Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def hexVal (c : Char) : Nat :=
  if c.toNat ≤ 57 then c.toNat-48 else c.toNat-87

def decodeHex : List Char → List Nat
  | a::b::cs => (16*hexVal a+hexVal b) :: decodeHex cs
  | _ => []

def candidates (t : Lift) : List (Nat × Nat) :=
  t.pairs.flatMap fun (j,e) =>
    (List.range t.k).flatMap fun i =>
      (List.range t.k).map fun h =>
        (t.lam*j%t.m+i*t.m, e+h*t.m)

/-- One checked obstruction per digit pair. A zero is permitted only
    when a necessary elementary condition fails. -/
def rejectOne (t : Lift) (ds : List Direct) (p : Nat × Nat) (idx : Nat) : Bool :=
  let n := t.m*t.k
  if good t.child n p.1 p.2 64 && qAll t.child n p.1 p.2 then
    if idx==0 then false
    else match ds[idx-1]? with
      | none => false
      | some d => !(directOK t.child d p.1 p.2)
  else true

def verifyDigitCert (ls : List (Nat × Nat)) (t : Lift) (text : String) : Bool :=
  let ds := ls.map fun (l,g) => makeDirect t.child l g
  let cs := candidates t
  let cert := decodeHex text.toList
  validLift t && text.length==2*cs.length && cert.length==cs.length &&
    (cs.zip cert).all (fun (p,i) => rejectOne t ds p i)

theorem zipWitness {α β : Type} (xs : List α) (ys : List β) (c : α)
    (hlen : xs.length=ys.length) (hc : c∈xs) :
    ∃ b : β, (c,b)∈xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hc
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rw [List.zip_cons_cons]
      rcases List.mem_cons.mp hc with he|he
      · subst x
        exact ⟨b,by simp⟩
      · have hh : xs.length=ys.length := by simpa using hlen
        obtain ⟨v,hv⟩ := ih ys hh he
        exact ⟨v,List.mem_cons.mpr (Or.inr hv)⟩

theorem rejectOneSound (t : Lift) (ds : List Direct) (p : Nat × Nat) (idx : Nat)
    (hg : good t.child (t.m*t.k) p.1 p.2 64=true)
    (hq : qAll t.child (t.m*t.k) p.1 p.2=true)
    (hl : ds.all (fun d => directOK t.child d p.1 p.2)=true) :
    rejectOne t ds p idx=false := by
  unfold rejectOne
  simp only [hg,hq,Bool.and_self,if_true]
  by_cases h : idx=0
  · simp [h]
  · have hh : (idx==0)=false := by simp [h]
    rw [hh]
    simp only [Bool.false_eq_true,if_false]
    cases hd : ds[idx-1]? with
    | none => rfl
    | some d =>
      have hm := List.mem_of_getElem? hd
      have hgood := List.all_eq_true.mp hl d hm
      simp [hgood]

/-- Every checked digit obstruction rules out all globally compatible lifts;
    the witness index is verified rather than trusted. -/
theorem digitCertSound (ls : List (Nat × Nat)) (t : Lift) (text : String)
    (hex : verifyDigitCert ls t text=true)
    (p : Nat × Nat) (hp : p∈candidates t)
    (hg : good t.child (t.m*t.k) p.1 p.2 64=true)
    (hq : qAll t.child (t.m*t.k) p.1 p.2=true)
    (hl : (ls.map (fun (l,g) => makeDirect t.child l g)).all
      (fun d => directOK t.child d p.1 p.2)=true) : False := by
  unfold verifyDigitCert at hex
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at hex
  have hlen := hex.1.2
  obtain ⟨idx,hi⟩ := zipWitness (candidates t) (decodeHex text.toList) p hlen.symm hp
  have h := List.all_eq_true.mp hex.2 (p,idx) hi
  have H := rejectOneSound t (ls.map (fun (l,g) => makeDirect t.child l g)) p idx hg hq hl
  rw [H] at h
  contradiction

theorem candidateComplete (t : Lift) (j e J E : Nat)
    (hm : 0<t.m) (hk : 0<t.k) (hp : (j,e)∈t.pairs)
    (hJ : J%t.m=t.lam*j%t.m) (hE : E%t.m=e) :
    (J%(t.m*t.k),E%(t.m*t.k))∈candidates t := by
  obtain ⟨i,hi,hi'⟩ := digitComplete t.m t.k J hm hk
  obtain ⟨z,hz,hz'⟩ := digitComplete t.m t.k E hm hk
  rw [hJ] at hi'
  rw [hE] at hz'
  unfold candidates
  apply List.mem_flatMap.mpr
  refine ⟨(j,e),hp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  exact List.mem_map.mpr ⟨z,List.mem_range.mpr hz,by rw [hi',hz']⟩

end Stage51
#print axioms Stage51.zipWitness
#print axioms Stage51.rejectOneSound
#print axioms Stage51.digitCertSound
#print axioms Stage51.candidateComplete
