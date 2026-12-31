import Std
import Sound51
namespace Stage52
abbrev Key := Nat × Nat × Nat
structure Memo (f : Key → Bool) where
  table : Std.HashMap Key Bool
  sound : ∀ k b, table[k]?=some b → b=f k

def empty (f : Key → Bool) : Memo f :=
  ⟨Std.HashMap.emptyWithCapacity 1024, by
    intro k b h
    rw [Std.HashMap.getElem?_emptyWithCapacity] at h
    contradiction⟩

abbrev Result (f : Key → Bool) (b : Bool) :=
  {p : Bool × Memo f // p.1=b}

def put {f : Key → Bool} (m : Memo f) (k : Key) (b : Bool) (hb : b=f k) : Memo f :=
  ⟨m.table.insert k b, by
    intro a v hv
    rw [Std.HashMap.getElem?_insert] at hv
    by_cases h : k=a
    · subst a
      simp at hv
      exact hv.symm.trans hb
    · have hne : (k==a)=false := by simp [h]
      simp [hne] at hv
      exact m.sound a v hv⟩

/-- Cache entries are proof-carrying: a hit is justified by the invariant.
    If the capacity limit is reached we evaluate directly, never guess. -/
def query (f : Key → Bool) (k : Key) (m : Memo f) : Result f (f k) :=
  match h : m.table[k]? with
  | some b => ⟨(b,m),m.sound k b h⟩
  | none =>
    let b := f k
    if m.table.size < 1000000 then ⟨(b,put m k b rfl),rfl⟩
    else ⟨(b,m),rfl⟩

def memoAll (f : Key → Bool) : (ks : List Key) → (m : Memo f) → Result f (ks.all f)
  | [],m => ⟨(true,m),rfl⟩
  | k::ks,m =>
    let r := query f k m
    if h : r.val.1=true then
      let q := memoAll f ks r.val.2
      ⟨q.val,by
        have h1 : f k=true := r.property.symm.trans h
        simpa [List.all_cons,h1] using q.property⟩
    else
      ⟨(false,r.val.2),by
        have hb : r.val.1=false := by cases he : r.val.1 <;> simp_all
        have h1 : f k=false := r.property.symm.trans hb
        simp [List.all_cons,h1]⟩

def memoAny (f : Key → Bool) (p : Nat → Bool)
    (step : ∀ i, Memo f → Result f (p i)) :
    (n : Nat) → (m : Memo f) → Result f (Stage51.anyBelow p n)
  | 0,m => ⟨(false,m),rfl⟩
  | n+1,m =>
    let r := step n m
    if h : r.val.1=true then
      ⟨(true,r.val.2),by
        have h1 : p n=true := r.property.symm.trans h
        simp [Stage51.anyBelow,h1]⟩
    else
      let q := memoAny f p step n r.val.2
      ⟨q.val,by
        have hb : r.val.1=false := by cases he : r.val.1 <;> simp_all
        have h1 : p n=false := r.property.symm.trans hb
        simpa [Stage51.anyBelow,h1] using q.property⟩

theorem memoAllCorrect (f : Key → Bool) (ks : List Key) (m : Memo f) :
    (memoAll f ks m).val.1=ks.all f := (memoAll f ks m).property

theorem memoAnyCorrect (f : Key → Bool) (p : Nat → Bool)
    (step : ∀ i, Memo f → Result f (p i)) (n : Nat) (m : Memo f) :
    (memoAny f p step n m).val.1=Stage51.anyBelow p n :=
  (memoAny f p step n m).property

end Stage52
#print axioms Stage52.memoAllCorrect
#print axioms Stage52.memoAnyCorrect
