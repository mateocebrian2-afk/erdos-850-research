import FinalChain50
namespace Stage54
open Stage50
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Only the seven refinement calls actually used by the finite chain.
    The older unrestricted Refines property included arbitrary k, even k=0;
    that is stronger than the normalization of a genuine integer solution. -/
structure RefinesUsed54 (good : Chart → Prop) : Prop where
  step11 : ∀ p∈w0, good p → ∃ c, c∈children p 11 ∧ good c
  step13 : ∀ p∈w11, good p → ∃ c, c∈children p 13 ∧ good c
  base17 : ∀ p∈Stage50.base17, good p → ∃ c, c∈children p 17 ∧ good c
  extra17 : ∀ p∈extra, good p → ∃ c, c∈children p 17 ∧ good c
  root19 : ∀ p∈roots12, good p → ∃ c, c∈children p 19 ∧ good c
  root23 : ∀ p∈roots12, good p → ∃ c, c∈children p 23 ∧ good c
  root29 : ∀ p∈roots12, good p → ∃ c, c∈children p 29 ∧ good c

def FreshRefines54 (good : Chart → Prop) : Prop :=
  ∀ p k, k∈([11,13,17,19,23,29]:List Nat) → m p%k≠0 → good p →
    ∃ c, c∈children p k ∧ good c

theorem usedFresh54 :
    w0.all (fun p => m p%11 != 0)=true ∧
    w11.all (fun p => m p%13 != 0)=true ∧
    Stage50.base17.all (fun p => m p%17 != 0)=true ∧
    extra.all (fun p => m p%17 != 0)=true ∧
    roots12.all (fun p => m p%19 != 0)=true ∧
    roots12.all (fun p => m p%23 != 0)=true ∧
    roots12.all (fun p => m p%29 != 0)=true := by native_decide

theorem refinesUsedOfFresh54 (good : Chart → Prop) (h : FreshRefines54 good) :
    RefinesUsed54 good := by
  rcases usedFresh54 with ⟨h11,h13,h17,he,h19,h23,h29⟩
  constructor
  · intro p hp hg
    exact h p 11 (by decide) (by simpa using List.all_eq_true.mp h11 p hp) hg
  · intro p hp hg
    exact h p 13 (by decide) (by simpa using List.all_eq_true.mp h13 p hp) hg
  · intro p hp hg
    exact h p 17 (by decide) (by simpa using List.all_eq_true.mp h17 p hp) hg
  · intro p hp hg
    exact h p 17 (by decide) (by simpa using List.all_eq_true.mp he p hp) hg
  · intro p hp hg
    exact h p 19 (by decide) (by simpa using List.all_eq_true.mp h19 p hp) hg
  · intro p hp hg
    exact h p 23 (by decide) (by simpa using List.all_eq_true.mp h23 p hp) hg
  · intro p hp hg
    exact h p 29 (by decide) (by simpa using List.all_eq_true.mp h29 p hp) hg

theorem stepGoodAt54 (good : Chart → Prop) (ps : List Chart) (k : Nat) (s : String)
    (href : ∀ p∈ps, good p → ∃ c, c∈children p k ∧ good c)
    (hlen : (ps.flatMap (fun p => children p k)).length=(bits s).length)
    (hr : Rejects good (ps.flatMap (fun p => children p k)) s)
    (p : Chart) (hp : p∈ps) (hg : good p) :
    ∃ c, c∈active (ps.flatMap (fun p => children p k)) s ∧ good c := by
  obtain ⟨c,hc,hg'⟩ := href p hp hg
  have hc' : c∈ps.flatMap (fun p => children p k) :=
    List.mem_flatMap.mpr ⟨p,hp,hc⟩
  exact ⟨c,goodActive good _ s hlen hr c hc' hg',hg'⟩

theorem forcePrimeAt54 (good : Chart → Prop) (B : Nat)
    (hdiv : ∀ c, good c → A c∣B)
    (ps : List Chart) (k : Nat) (s : String)
    (href : ∀ p∈ps, good p → ∃ c, c∈children p k ∧ good c)
    (hlen : (ps.flatMap (fun p => (children p k).map (fun c => (p,c)))).length=(bits s).length)
    (hr : ProjRejects good ps k s) (hgr : grows ps k s=true)
    (p : Chart) (hp : p∈ps) (hg : good p) :
    k∣B ∧ p∈activeParents ps k s := by
  obtain ⟨c,hc,hgc⟩ := href p hp hg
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

theorem conditionalClosureAt54 (good : Chart → Prop) (B : Nat)
    (hB : 0<B) (hcap : B<420000000000)
    (href : RefinesUsed54 good) (hdiv : ∀ c, good c → A c∣B)
    (hstart : ∃ c, c∈init ∧ good c)
    (h0 : Rejects good init f0)
    (h11 : Rejects good r11 f11)
    (h13 : Rejects good r13 f13)
    (hx : Rejects good extras17 fextra)
    (h17 : ProjRejects good base17 17 f17)
    (h19 : ProjRejects good roots12 19 f19)
    (h23 : ProjRejects good roots12 23 f23)
    (h29 : ProjRejects good roots12 29 f29) : False := by
  obtain ⟨p,hp,hgp⟩ := hstart
  have hp0 : p∈w0 := goodActive good init f0 len0 h0 p hp hgp
  obtain ⟨p11,hp11,hg11⟩ := stepGoodAt54 good w0 11 f11 href.step11 len11 h11 p hp0 hgp
  obtain ⟨p13,hp13,hg13⟩ := stepGoodAt54 good w11 13 f13 href.step13 len13 h13 p11 hp11 hg11
  have hp13' : p13∈w13 := hp13
  have H := List.all_eq_true.mp part30 p13 hp13'
  rcases Bool.or_eq_true_iff.mp H with H|H
  · have hb : p13∈base17 := List.contains_iff_mem.mp H
    obtain ⟨d17,hr12⟩ := forcePrimeAt54 good B hdiv base17 17 f17 href.base17 len17 h17 grow17 p13 hb hg13
    obtain ⟨d19,_⟩ := forcePrimeAt54 good B hdiv roots12 19 f19 href.root19 len19 h19 grow19 p13 hr12 hg13
    obtain ⟨d23,_⟩ := forcePrimeAt54 good B hdiv roots12 23 f23 href.root23 len23 h23 grow23 p13 hr12 hg13
    obtain ⟨d29,_⟩ := forcePrimeAt54 good B hdiv roots12 29 f29 href.root29 len29 h29 grow29 p13 hr12 hg13
    have ha := List.all_eq_true.mp rootValues p13 hr12
    have ha' : A p13=2162160 ∨ A p13=2882880 ∨ A p13=4324320 ∨ A p13=8648640 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at ha
      rcases ha with ((h|h)|h)|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have cop17 : (A p13).Coprime 17 := by
      rcases ha' with h|h|h|h <;> rw [h] <;> decide
    have cop19 : (A p13*17).Coprime 19 := by
      rcases ha' with h|h|h|h <;> rw [h] <;> decide
    have cop23 : (A p13*17*19).Coprime 23 := by
      rcases ha' with h|h|h|h <;> rw [h] <;> decide
    have cop29 : (A p13*17*19*23).Coprime 29 := by
      rcases ha' with h|h|h|h <;> rw [h] <;> decide
    have d1 := cop17.mul_dvd_of_dvd_of_dvd (hdiv p13 hg13) d17
    have d2 := cop19.mul_dvd_of_dvd_of_dvd d1 d19
    have d3 := cop23.mul_dvd_of_dvd_of_dvd d2 d23
    have d4 := cop29.mul_dvd_of_dvd_of_dvd d3 d29
    have lo := Nat.le_of_dvd hB d4
    have low : 465817912560≤A p13*17*19*23*29 := by
      rcases ha' with h|h|h|h <;> rw [h] <;> decide
    omega
  · have he : p13∈extra := List.contains_iff_mem.mp H
    obtain ⟨c,hc,_⟩ := stepGoodAt54 good extra 17 fextra href.extra17 lenExtra hx p13 he hg13
    rw [show extra.flatMap (fun p => children p 17)=extras17 from rfl,emptyExtra] at hc
    exact List.not_mem_nil hc


end Stage54
#print axioms Stage54.usedFresh54
#print axioms Stage54.refinesUsedOfFresh54
#print axioms Stage54.conditionalClosureAt54
