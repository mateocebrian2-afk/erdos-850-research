import Main116
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2300000

/-- Directions of change in the second coordinate while fixing the first. -/
def movableRank117 {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (V : Submodule K (A × B)) : Submodule K B :=
  V.comap (LinearMap.inr K A B)

theorem splitRank117 {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    (V : Submodule K (A × B)) :
    Module.finrank K (V.map (LinearMap.fst K A B)) +
      Module.finrank K (movableRank117 V) = Module.finrank K V := by
  let f := (LinearMap.fst K A B).comp V.subtype
  let g := (LinearMap.snd K A B).comp (V.subtype.comp (LinearMap.ker f).subtype)
  have he : LinearMap.range g = movableRank117 V := by
    ext b
    change (∃ x : LinearMap.ker f, x.val.val.2=b) ↔ ((0:A),b) ∈ V
    constructor
    · rintro ⟨x,rfl⟩
      have hh : x.val.val.1=0 := x.property
      rw [←hh]
      exact x.val.property
    intro h
    exact ⟨⟨⟨(0,b),h⟩,rfl⟩,rfl⟩
  have hi : Function.Injective g := by
    intro x y he
    have hx : x.val.val.1=0 := x.property
    have hy : y.val.val.1=0 := y.property
    exact Subtype.ext (Subtype.ext (Prod.ext (hx.trans hy.symm) he))
  have hr : LinearMap.range f = V.map (LinearMap.fst K A B) := by
    unfold f
    rw [LinearMap.range_comp,Submodule.range_subtype]
  rw [←hr,←he,LinearMap.finrank_range_of_inj hi]
  exact LinearMap.finrank_range_add_finrank_ker f

/-- An exact dimension count and a lower bound for independent restrictions.
Each restriction is constant on every nonempty fiber of the first projection. -/
theorem linearRank117 {K A B ι : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    [Fintype ι] (c : ι → A × B) :
    let V := Submodule.span K (Set.range c)
    let I := V.map (LinearMap.fst K A B)
    let W := movableRank117 V
    Module.finrank K I + Module.finrank K B =
      Module.finrank K V + Module.finrank K W.dualAnnihilator ∧
    Module.finrank K I + Module.finrank K B ≤
      Fintype.card ι + Module.finrank K W.dualAnnihilator ∧
    ∀ a b b', (a,b) ∈ V → (a,b') ∈ V →
      ∀ φ ∈ W.dualAnnihilator, φ b = φ b' := by
  classical
  intro V I W
  have hs : Module.finrank K I + Module.finrank K W = Module.finrank K V := splitRank117 V
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hr : Module.finrank K V ≤ Fintype.card ι := by
    have h := finrank_span_le_card (R:=K) (Set.range c)
    rw [Set.toFinset_card] at h
    exact h.trans (Fintype.card_range_le c)
  refine ⟨by omega,by omega,?_⟩
  intro a b b' h h' φ hφ
  have hd : b-b' ∈ W := by
    change ((0:A),b-b')∈V
    simpa using V.sub_mem h h'
  exact sub_eq_zero.mp (by rw [←map_sub];exact (Submodule.mem_dualAnnihilator φ).mp hφ _ hd)

end Stage117

