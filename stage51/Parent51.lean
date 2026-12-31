import Sound51
namespace Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- All live residue pairs, not just the first witness. -/
def collect (c : Case) (Ereq : Nat) : Prepared → Nat → Nat → Nat → List (Nat × Nat)
  | [],_,j,e => [(j,e)]
  | (k,ts)::rest,m,j,e =>
    let n := m*k
    (List.range k).flatMap fun i =>
      let J := j+i*m
      if J.gcd (n.gcd c.A) != 1 || J.gcd (n.gcd c.S) != 1 then []
      else (List.range k).flatMap fun z =>
        let E := e+z*m
        if good c n J E Ereq && qAll c n J E &&
          ts.all (fun t => localOK t c.u J E)
        then collect c Ereq rest n J E else []

theorem collectComplete (c : Case) (Ereq : Nat) (ps : Prepared)
    (m J E M : Nat) (hm : 0<m)
    (hM : ps.foldl (fun n (k,_) => n*k) m=M)
    (hc : Compatible c Ereq ps m J E) :
    (J%M,E%M)∈collect c Ereq ps m (J%m) (E%m) := by
  induction ps generalizing m with
  | nil =>
    simp at hM
    subst M
    simp [collect]
  | cons p rest ih =>
    rcases p with ⟨k,ts⟩
    rcases hc with ⟨hk,hg,hq,hl,hr⟩
    obtain ⟨i,hi,hJ⟩ := digitComplete m k J hm hk
    obtain ⟨z,hz,hE⟩ := digitComplete m k E hm hk
    have hgood := hg
    unfold good at hgood
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at hgood
    have hA := hgood.1.1.1.1
    have hS := hgood.1.1.1.2
    have hrec := ih (m*k) (Nat.mul_pos hm hk) hM hr
    unfold collect
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    rw [hJ]
    simp [hA,hS]
    refine ⟨z,hz,?_⟩
    rw [hE]
    exact ⟨⟨⟨hg,hq⟩,List.all_eq_true.mp hl⟩,hrec⟩

/-- Direct field powers for larger primes; no huge discrete-log table. -/
structure Direct where
  l : Nat
  g : Nat
  G : Nat
  N : Nat
  inv : Nat
  step : Nat

def makeDirect (c : Case) (l g : Nat) : Direct :=
  let L := l-1
  let G := Nat.gcd c.A L
  ⟨l,g,G,L/G,c.invA%G,mpow l g G⟩

@[inline] def directOK (c : Case) (T : Direct) (j e : Nat) : Bool :=
  let l := T.l
  let a := (T.G-((j%T.G)*T.inv)%T.G)%T.G
  let x0 := mpow l 2 a
  let w := mpow l 2 (j%(l-1))
  let v := mpow l 3 (e%(l-1))
  anyBelow (fun i =>
    let x := x0*(mpow l T.step i)%l
    let y := (v*(mpow l (x+1) c.u)+l-1)%l
    x != l-1 && y != 0 && mpow l y (c.A%(l-1)) == w*(mpow l x (c.S%(l-1)))%l) T.N

def parentPairs (fs : Fields) (large : List (Nat × Nat)) (c : Case) : List (Nat × Nat) :=
  let ds := large.map fun (l,g) => makeDirect c l g
  (collect c 64 (prepare c fs) 1 0 0).filter fun (j,e) =>
    ds.all (fun t => directOK c t j e)

def samePairs (xs ys : List (Nat × Nat)) : Bool :=
  xs.length==ys.length && xs.all (fun p => ys.contains p) && ys.all (fun p => xs.contains p)

theorem parentComplete (fs : Fields) (large : List (Nat × Nat)) (c : Case)
    (M J E : Nat)
    (hM : (prepare c fs).foldl (fun n (k,_) => n*k) 1=M)
    (hc : Compatible c 64 (prepare c fs) 1 J E)
    (hd : (large.map (fun (l,g) => makeDirect c l g)).all
      (fun t => directOK c t (J%M) (E%M))=true) :
    (J%M,E%M)∈parentPairs fs large c := by
  have H := collectComplete c 64 (prepare c fs) 1 J E M (by decide) hM hc
  simp only [Nat.mod_one] at H
  unfold parentPairs
  exact List.mem_filter.mpr ⟨H,hd⟩

end Stage51
#print axioms Stage51.collectComplete
#print axioms Stage51.parentComplete
