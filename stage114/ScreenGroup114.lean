import MainGroup114
import Reduce114

/-! A certificate for every rejection by the supported-residue test.
The ambient unit group may be noncyclic. -/
namespace Stage114

def obstructGroup114 {m : ℕ} (g : ℕ) (w : (ZMod m)ˣ) : Prop :=
  ∃ (K : Type) (_ : CommGroup K), Finite K ∧ IsCyclic K ∧ IsPrimePow (Nat.card K) ∧
    ∃ χ : (ZMod m)ˣ →* K, (∀ a ∈ primes114 m g, χ a = 1) ∧ χ w ≠ 1

theorem imageGroup114 {m : ℕ} (_hm : 0<m) (g : ℕ) (w : (ZMod m)ˣ) :
    w ∉ image114 m g ↔ obstructGroup114 g w := by
  letI : NeZero m := ⟨_hm.ne'⟩
  constructor
  · intro hn
    obtain ⟨T,ht,hne,hcy,hp⟩ := separatorGroup114 (image114 m g) hn
    refine ⟨(ZMod m)ˣ ⧸ T,inferInstance,inferInstance,hcy,isPrimePow_iff_unique_prime_dvd.mpr hp,
      QuotientGroup.mk' T,?_,mt (QuotientGroup.eq_one_iff _).mp hne⟩
    intro a ha
    exact (QuotientGroup.eq_one_iff _).mpr (ht (Subgroup.subset_closure ha))
  rintro ⟨K,hK,_,_,_,χ,hχ,hne⟩ hw
  have hh : image114 m g ≤ χ.ker := (Subgroup.closure_le _).mpr (fun a ha => hχ a ha)
  exact hne (hh hw)

/-- The stripped target is a unit. Either the gcd has a forbidden prime,
or a single prime-power cyclic character rejects the simultaneous target. -/
theorem screenGroup114 {M : ℕ} (hM : 0<M) (B t : ℕ) :
    let g := t.gcd M
    let w := ZMod.unitOfCoprime (t/g) (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right t hM))
    ¬ screen114 B M t ↔ ¬supported114 B g ∨ obstructGroup114 g w := by
  intro g w
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hM
  have hm : 0<M/g := Nat.div_pos (Nat.le_of_dvd hM (Nat.gcd_dvd_right _ _)) hg
  have he : (w : ZMod (M/g))=↑(t/g) := ZMod.coe_unitOfCoprime _ _
  rw [←imageGroup114 hm]
  constructor
  · intro hn
    by_cases h : supported114 B g
    · exact Or.inr (fun hw => hn ⟨h,w,hw,he⟩)
    exact Or.inl h
  rintro (hb|hw) ⟨h,a,ha,ea⟩
  · exact hb h
  have hh : a=w := Units.ext (ea.trans he.symm)
  exact hw (hh ▸ ha)

end Stage114
