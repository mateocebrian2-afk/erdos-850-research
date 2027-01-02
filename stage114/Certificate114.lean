import Positive114

/-! A single character on at most r+1 full local groups. -/
namespace Stage114
universe w v
set_option maxHeartbeats 1500000

theorem certificate114 {ι : Type*} {J : Type w} [Fintype ι] {G : J → Type v}
    [∀ j, CommGroup (G j)] [∀ j, Finite (G j)]
    (x : ∀ j, ι → G j) (a : ∀ j, G j) (s : Finset J) (B : ι → ℕ) :
    (¬∃ e : ι → ℕ, (∀ i, B i < e i) ∧ ∀ j ∈ s, ∏ i, (x j i)^(e i) = a j) ↔
      ∃ t : Finset J, t⊆s ∧ t.card≤Fintype.card ι+1 ∧
        ∃ (K : Type (max w v)) (_ : CommGroup K), Finite K ∧ IsCyclic K ∧
          IsPrimePow (Nat.card K) ∧ ∃ χ : (∀ j : ↥t, G j.val) →* K,
            (∀ i, χ (fun j => x j.val i)=1) ∧ χ (fun j => a j.val)≠1 := by
  classical
  rw [positiveSparse114 x a s B]
  constructor
  · intro hn
    obtain ⟨t,ht⟩ := not_forall.mp hn
    obtain ⟨hs,ht'⟩ := _root_.not_imp.mp ht
    obtain ⟨hc,hn'⟩ := _root_.not_imp.mp ht'
    let F : ι → (∀ j : ↥t, G j.val) := fun i j => x j.val i
    let A : ∀ j : ↥t, G j.val := fun j => a j.val
    have hh : ¬∃ e : ι → ℕ, (∀ i, B i < e i) ∧
        (∏ i, (F i)^(e i)) = A ∧ (∏ i, (F i)^(e i)) = A := by
      rintro ⟨e,he,hf,_⟩
      exact hn' ⟨e,he,fun j hj => by
        simpa only [Finset.prod_apply,Pi.pow_apply] using congrFun hf ⟨j,hj⟩⟩
    obtain ⟨K,hK,hfin,hcy,hpp,f,g,hfg,hne⟩ := (mainGroup114 F F A A B).mp hh
    exact ⟨t,hs,hc,K,hK,hfin,hcy,hpp,f/g,fun i => div_eq_one.mpr (hfg i),
      mt div_eq_one.mp hne⟩
  rintro ⟨t,hs,hc,K,hK,_,_,_,χ,hx,ha⟩ h
  obtain ⟨e,_,he⟩ := h t hs hc
  apply ha
  have hh : (∏ i, (fun j : ↥t => x j.val i)^(e i)) = (fun j : ↥t => a j.val) := by
    funext j
    simpa only [Finset.prod_apply,Pi.pow_apply] using he j.val j.property
  rw [←hh,map_prod]
  exact Finset.prod_eq_one (fun i _ => by rw [map_pow,hx i,one_pow])

end Stage114
