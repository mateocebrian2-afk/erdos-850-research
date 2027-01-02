import Linear114

/-! A finite inconsistency for r integer exponents has a certificate
involving at most r+1 coordinates. Each coordinate may be a whole group. -/
namespace Stage114
set_option maxHeartbeats 1500000

theorem small114 {ι J : Type*} [Fintype ι]
    (K : J → AddSubgroup ((ι → ℤ) × ℤ)) (s : Finset J)
    (hn : ¬∃ e : ι → ℤ, ∀ j ∈ s, (e, (1:ℤ)) ∈ K j) :
    ∃ t : Finset J, t⊆s ∧ t.card≤Fintype.card ι + 1 ∧
      ¬∃ e : ι → ℤ, ∀ j ∈ t, (e, (1:ℤ)) ∈ K j := by
  classical
  let bad := fun t : Finset J => ¬∃ e : ι → ℤ, ∀ j ∈ t, (e, (1:ℤ)) ∈ K j
  let T := s.powerset.filter bad
  have ht : T.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),hn⟩⟩
  obtain ⟨t,ht,hm⟩ := Finset.exists_min_image T Finset.card ht
  obtain ⟨hs,hb⟩ := Finset.mem_filter.mp ht
  refine ⟨t,Finset.mem_powerset.mp hs,?_,hb⟩
  have he (i : ↥t) : ∃ e : ι → ℤ, ∀ j ∈ t.erase i.val, (e, (1:ℤ)) ∈ K j := by
    by_contra h
    have hh : t.erase i.val ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hs)),h⟩
    exact (Finset.card_erase_lt_of_mem i.property).not_ge (hm _ hh)
  choose e he' using he
  let P : ((ι → ℤ) × ℤ) →+ ℤ := {toFun := Prod.snd, map_zero' := rfl, map_add' := by intros;rfl}
  have hw := affine114 (fun j : ↥t => K j.val) P (fun i => (e i, (1:ℤ))) (fun _ => rfl)
    (fun i j h => he' i j.val (Finset.mem_erase.mpr
      ⟨fun h' => h (Subtype.ext h'.symm),j.property⟩)) (by
        rintro ⟨⟨b,a⟩,hp,h⟩
        change a=1 at hp
        subst a
        exact hb ⟨b,fun j hj => h ⟨j,hj⟩⟩)
  simpa only [Fintype.card_coe,Module.finrank_prod,Module.finrank_pi,Module.finrank_self] using
    hw.fintype_card_le_finrank

end Stage114
