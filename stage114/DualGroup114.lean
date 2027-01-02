import CyclicGroup114

/-! Exact obstructions by pairs of homomorphisms into a common target. -/
namespace Stage114
universe u v
variable {ι : Type*} {G : Type u} {H : Type v} [CommGroup G] [CommGroup H]

theorem quotientGroup114 (T : Subgroup (G × H)) :
    ∃ f : G →* ((G × H) ⧸ T), ∃ g : H →* ((G × H) ⧸ T),
      ∀ a b, f a = g b ↔ (a,b) ∈ T := by
  let π := QuotientGroup.mk' T
  let f := π.comp (MonoidHom.inl G H)
  let g := π.comp (MonoidHom.inr G H)
  refine ⟨f,g⁻¹,?_⟩
  intro a b
  change π (a,1) = (π (1,b))⁻¹ ↔ (a,b) ∈ T
  rw [←mul_eq_one_iff_eq_inv,←map_mul]
  simp [π,Prod.mul_def]

/-- Obstruction by two homomorphisms into a common abelian group.
Both the number of generators and the two groups can be infinite. -/
theorem dualGroup114 (x : ι → G) (y : ι → H) (a : G) (b : H) :
    (a,b) ∉ jointGroup114 x y ↔
      ∃ (K : Type (max u v)) (_ : CommGroup K), ∃ f : G →* K, ∃ g : H →* K,
        (∀ i, f (x i)=g (y i)) ∧ f a≠g b := by
  constructor
  · intro hn
    obtain ⟨f,g,hfg⟩ := quotientGroup114 (jointGroup114 x y)
    exact ⟨_,inferInstance,f,g,fun i => (hfg _ _).mpr (generatorGroup114 x y i),
      mt (hfg _ _).mp hn⟩
  rintro ⟨K,hK,f,g,hfg,hne⟩ he
  exact hne (agreeGroup114 f g hfg he)

/-- In finite abelian groups it suffices to use one common cyclic
target of prime-power order. The separating prime is unrestricted. -/
theorem primeDualGroup114 [Finite G] [Finite H] (x : ι → G) (y : ι → H) (a : G) (b : H) :
    (a,b) ∉ jointGroup114 x y ↔
      ∃ (K : Type (max u v)) (_ : CommGroup K), Finite K ∧ IsCyclic K ∧
        (∃! p : ℕ, p.Prime ∧ p∣Nat.card K) ∧
        ∃ f : G →* K, ∃ g : H →* K, (∀ i, f (x i)=g (y i)) ∧ f a≠g b := by
  constructor
  · intro hn
    obtain ⟨T,ht,hne,hcy,hp⟩ := separatorGroup114 (jointGroup114 x y) hn
    obtain ⟨f,g,hfg⟩ := quotientGroup114 T
    exact ⟨(G × H) ⧸ T,inferInstance,inferInstance,hcy,hp,f,g,
      fun i => (hfg _ _).mpr (ht (generatorGroup114 x y i)),mt (hfg _ _).mp hne⟩
  rintro ⟨K,hK,_,_,_,f,g,hfg,hne⟩ he
  exact hne (agreeGroup114 f g hfg he)

end Stage114
