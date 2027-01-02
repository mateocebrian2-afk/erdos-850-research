import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Exponent

/-! Simultaneous relations between arbitrary multiplicative groups. -/
namespace Stage114
variable {ι G H : Type*} [Group G] [Group H]

/-- Every generator must be used on both sides of the same word. -/
def jointGroup114 (x : ι → G) (y : ι → H) : Subgroup (G × H) :=
  Subgroup.closure (Set.range fun i => (x i, y i))

/-- The possible targets when the source word gives one. -/
def verticalGroup114 (x : ι → G) (y : ι → H) : Subgroup H :=
  (jointGroup114 x y).comap (MonoidHom.inr G H)

theorem generatorGroup114 (x : ι → G) (y : ι → H) (i : ι) :
    (x i, y i) ∈ jointGroup114 x y :=
  Subgroup.subset_closure ⟨i,rfl⟩

theorem fiberGroup114 {x : ι → G} {y : ι → H} {a : G} {b c : H}
    (hb : (a,b) ∈ jointGroup114 x y) :
    (a,c) ∈ jointGroup114 x y ↔ b⁻¹*c ∈ verticalGroup114 x y := by
  change _ ↔ (1,b⁻¹*c) ∈ jointGroup114 x y
  constructor
  · intro hc
    simpa [Prod.mul_def] using
      (jointGroup114 x y).mul_mem ((jointGroup114 x y).inv_mem hb) hc
  intro hc
  simpa [Prod.mul_def] using (jointGroup114 x y).mul_mem hb hc

theorem uniqueGroup114 (x : ι → G) (y : ι → H) :
    verticalGroup114 x y = ⊥ ↔
      ∀ a b c, (a,b) ∈ jointGroup114 x y → (a,c) ∈ jointGroup114 x y → b=c := by
  constructor
  · intro hv a b c hb hc
    have hh := (fiberGroup114 hb).mp hc
    rw [hv,Subgroup.mem_bot] at hh
    exact inv_mul_eq_one.mp hh
  intro hu
  apply bot_unique
  intro h hh
  exact Subgroup.mem_bot.mpr (hu 1 h 1 hh (jointGroup114 x y).one_mem)

/-- Source subgroup, allowing arbitrary simultaneous products of prime powers. -/
def sourceGroup114 (x : ι → G) : Subgroup G := Subgroup.closure (Set.range x)

theorem projectionGroup114 (x : ι → G) (y : ι → H) (a : G) :
    a ∈ sourceGroup114 x ↔ ∃ b, (a,b) ∈ jointGroup114 x y := by
  constructor
  · intro ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact ⟨_,generatorGroup114 x y i⟩
    | one => exact ⟨1,(jointGroup114 x y).one_mem⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a',ha'⟩ := ha
      obtain ⟨b',hb'⟩ := hb
      exact ⟨a'*b',(jointGroup114 x y).mul_mem ha' hb'⟩
    | inv a _ ha =>
      obtain ⟨b,hb⟩ := ha
      exact ⟨b⁻¹,(jointGroup114 x y).inv_mem hb⟩
  rintro ⟨b,hb⟩
  have he : jointGroup114 x y ≤ (sourceGroup114 x).comap (MonoidHom.fst G H) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Subgroup.subset_closure (k:=Set.range x) ⟨i,rfl⟩
  exact he hb

/-- The two projections are linked by a homomorphism on the generated source
precisely when the vertical kernel is trivial. No commutativity is used. -/
theorem descentGroup114 (x : ι → G) (y : ι → H) :
    verticalGroup114 x y = ⊥ ↔
      ∃ f : sourceGroup114 x →* H, ∀ a : sourceGroup114 x, ∀ b,
        ((a:G),b) ∈ jointGroup114 x y ↔ f a=b := by
  constructor
  · intro hv
    have hu := (uniqueGroup114 x y).mp hv
    have ht (a : sourceGroup114 x) := (projectionGroup114 x y a).mp a.property
    choose g hg using ht
    let f : sourceGroup114 x →* H :=
      { toFun := g
        map_one' := hu _ _ _ (hg 1) (jointGroup114 x y).one_mem
        map_mul' := fun a b => hu _ _ _ (hg (a*b)) ((jointGroup114 x y).mul_mem (hg a) (hg b)) }
    exact ⟨f,fun a b => ⟨hu _ _ _ (hg a),fun he => he ▸ hg a⟩⟩
  rintro ⟨f,hf⟩
  apply (uniqueGroup114 x y).mpr
  intro a b c hb hc
  let a' : sourceGroup114 x := ⟨a,(projectionGroup114 x y a).mpr ⟨b,hb⟩⟩
  exact ((hf a' b).mp hb).symm.trans ((hf a' c).mp hc)

theorem agreeGroup114 {K : Type*} [Group K] {x : ι → G} {y : ι → H}
    (f : G →* K) (g : H →* K) (h : ∀ i, f (x i)=g (y i)) {a : G} {b : H}
    (he : (a,b) ∈ jointGroup114 x y) : f a=g b := by
  have hsub : jointGroup114 x y ≤ MonoidHom.eqLocus
      (f.comp (MonoidHom.fst G H)) (g.comp (MonoidHom.snd G H)) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  exact hsub he

end Stage114
