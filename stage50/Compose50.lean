import FullCoverage50
namespace Stage50

theorem flagExists {α : Type} (xs : List α) (bs : List Bool) (c : α)
    (hlen : xs.length=bs.length) (hc : c∈xs) :
    ∃ b : Bool, (c,b)∈xs.zip bs := by
  induction xs generalizing bs with
  | nil => simp at hc
  | cons x xs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      rw [List.zip_cons_cons]
      rcases List.mem_cons.mp hc with he|he
      · subst x
        exact ⟨b,by simp⟩
      · have hh : xs.length=bs.length := by simpa using hlen
        obtain ⟨v,hv⟩ := ih bs hh he
        exact ⟨v,List.mem_cons.mpr (Or.inr hv)⟩

def Rejects (good : Chart → Prop) (xs : List Chart) (s : String) : Prop :=
  ∀ c, (c,false)∈xs.zip (bits s) → ¬good c

theorem goodActive (good : Chart → Prop) (xs : List Chart) (s : String)
    (hlen : xs.length=(bits s).length) (hr : Rejects good xs s)
    (c : Chart) (hc : c∈xs) (hg : good c) : c∈active xs s := by
  obtain ⟨b,hb⟩ := flagExists xs (bits s) c hlen hc
  cases b with
  | false => exact False.elim (hr c hb hg)
  | true =>
    unfold active
    apply List.mem_map.mpr
    exact ⟨(c,true),List.mem_filter.mpr ⟨hb,rfl⟩,rfl⟩

def Refines (good : Chart → Prop) : Prop :=
  ∀ p k, good p → ∃ c, c∈children p k ∧ good c

theorem stepGood (good : Chart → Prop) (href : Refines good)
    (ps : List Chart) (k : Nat) (s : String)
    (hlen : (ps.flatMap (fun p => children p k)).length=(bits s).length)
    (hr : Rejects good (ps.flatMap (fun p => children p k)) s)
    (p : Chart) (hp : p∈ps) (hg : good p) :
    ∃ c, c∈active (ps.flatMap (fun p => children p k)) s ∧ good c := by
  obtain ⟨c,hc,hg'⟩ := href p k hg
  have hc' : c∈ps.flatMap (fun p => children p k) :=
    List.mem_flatMap.mpr ⟨p,hp,hc⟩
  exact ⟨c,goodActive good _ s hlen hr c hc' hg',hg'⟩

def ProjRejects (good : Chart → Prop) (ps : List Chart) (k : Nat) (s : String) : Prop :=
  ∀ p c, ((p,c),false)∈projRows ps k s → ¬good c

theorem forcePrime (good : Chart → Prop) (B : Nat)
    (href : Refines good) (hdiv : ∀ c, good c → A c∣B)
    (ps : List Chart) (k : Nat) (s : String)
    (hlen : (ps.flatMap (fun p => (children p k).map (fun c => (p,c)))).length=(bits s).length)
    (hr : ProjRejects good ps k s) (hgr : grows ps k s=true)
    (p : Chart) (hp : p∈ps) (hg : good p) :
    k∣B ∧ p∈activeParents ps k s := by
  obtain ⟨c,hc,hgc⟩ := href p k hg
  have hpc : (p,c)∈ps.flatMap (fun p => (children p k).map (fun c => (p,c))) :=
    List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨c,hc,rfl⟩⟩
  obtain ⟨b,hb⟩ := flagExists _ (bits s) (p,c) hlen hpc
  have hb' : ((p,c),b)∈projRows ps k s := hb
  cases b with
  | false => exact False.elim (hr p c hb' hgc)
  | true =>
    have H := (List.all_eq_true.mp hgr) ((p,c),true) hb'
    have hAc : A c=k*A p := by simpa using H
    constructor
    · have h := hdiv c hgc
      rw [hAc] at h
      exact Nat.dvd_trans (Nat.dvd_mul_right k (A p)) h
    · unfold activeParents
      exact List.mem_map.mpr ⟨((p,c),true),List.mem_filter.mpr ⟨hb',rfl⟩,rfl⟩

end Stage50
#print axioms Stage50.flagExists
#print axioms Stage50.goodActive
#print axioms Stage50.stepGood
#print axioms Stage50.forcePrime
