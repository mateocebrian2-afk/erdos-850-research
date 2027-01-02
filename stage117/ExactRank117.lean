import JointRank117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2300000

theorem positiveRank117 {ℓ : ℕ} [Fact ℓ.Prime] {V ι : Type*} [Fintype ι]
    [AddCommGroup V] [Module (ZMod ℓ) V] (c : ι → V) (x : V) (L : ι → ℕ) :
    x ∈ Submodule.span (ZMod ℓ) (Set.range c) ↔
      ∃ e : ι → ℕ, (∀ i, L i<e i) ∧ (∑ i, e i • c i)=x := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨f,h⟩
    let e := fun i => (f i).val+ℓ*(L i+1)
    refine ⟨e,?_,?_⟩
    · intro i
      have hh := Nat.le_mul_of_pos_left (L i+1) (Fact.out : ℓ.Prime).pos
      unfold e
      omega
    rw [←h]
    apply Finset.sum_congr rfl
    intro i _
    have he : (e i : ZMod ℓ)=f i := by
      unfold e
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero]
    rw [←Nat.cast_smul_eq_nsmul (R:=ZMod ℓ),he]
  rintro ⟨e,_,h⟩
  refine ⟨fun i => (e i : ZMod ℓ),?_⟩
  simpa only [Nat.cast_smul_eq_nsmul] using h

/-- All the stated linear tests together are sufficient for the selected
characters, even with arbitrary lower bounds on the common exponents. -/
theorem exactRank117 {ℓ : ℕ} [Fact ℓ.Prime] {A B ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module (ZMod ℓ) A] [AddCommGroup B] [Module (ZMod ℓ) B]
    (c : ι → A × B) {a : A} {b : B}
    (h : (a,b) ∈ Submodule.span (ZMod ℓ) (Set.range c)) (t : B) (L : ι → ℕ) :
    let V := Submodule.span (ZMod ℓ) (Set.range c)
    let W := movableRank117 V
    (∀ φ ∈ W.dualAnnihilator, φ t=φ b) ↔
      ∃ e : ι → ℕ, (∀ i, L i<e i) ∧ (∑ i, e i • c i)=(a,t) := by
  intro V W
  rw [←positiveRank117 (ℓ:=ℓ) c (a,t) L]
  constructor
  · intro ht
    have hh : t-b ∈ W := by
      rw [←Subspace.dualAnnihilator_dualCoannihilator_eq (W:=W)]
      apply (Submodule.mem_dualCoannihilator _).mpr
      intro φ hφ
      rw [map_sub,ht φ hφ,sub_self]
    change ((0:A),t-b)∈V at hh
    simpa using V.add_mem hh h
  intro ht φ hφ
  have hh : t-b ∈ W := by
    change ((0:A),t-b)∈V
    simpa using V.sub_mem ht h
  exact sub_eq_zero.mp (by rw [←map_sub];exact (Submodule.mem_dualAnnihilator φ).mp hφ _ hh)

end Stage117

