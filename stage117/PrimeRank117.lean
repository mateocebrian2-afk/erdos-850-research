import ColumnRank117
import Mathlib.FieldTheory.Finite.Basic

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2300000

/-- Existence of a full character at a prime admitting a chosen common
period. The extension to nonunits is arbitrary and chosen as zero. -/
theorem primeRank117 {s p ℓ : ℕ} (hp : p.Prime) (hd : ℓ∣p-1) (hs : ¬p∣s) :
    ∃ χ : ℕ → ZMod ℓ, charRank117 s p χ ∧
      ∀ a : ZMod ℓ, ∃ n : ℕ, n.Coprime p ∧ χ n=a := by
  letI : Fact p.Prime := ⟨hp⟩
  let e := (zmodCyclicMulEquiv (inferInstance : IsCyclic (ZMod p)ˣ)).symm
  have hh : ℓ∣Nat.card (ZMod p)ˣ := by
    rwa [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp]
  let f := ZMod.castHom hh (ZMod ℓ)
  let χ := fun n : ℕ => if hn : n.Coprime p then
      f (Multiplicative.toAdd (e (ZMod.unitOfCoprime n hn))) else 0
  have hu {a : ℕ} (ha : supported114 s a) : a.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hs (ha.2 _ hp h))).symm
  refine ⟨χ,⟨?_,?_,?_⟩,?_⟩
  · have he : ZMod.unitOfCoprime 1 (Nat.coprime_one_left p) = (1 : (ZMod p)ˣ) := by
      apply Units.ext
      simp
    unfold χ
    rw [dif_pos (Nat.coprime_one_left p),he,map_one]
    exact map_zero f
  · intro a b ha hb
    have hc := (hu ha).mul_left (hu hb)
    have he : ZMod.unitOfCoprime (a*b) hc =
        ZMod.unitOfCoprime a (hu ha)*ZMod.unitOfCoprime b (hu hb) := by
      apply Units.ext
      simp
    unfold χ
    rw [dif_pos hc,dif_pos (hu ha),dif_pos (hu hb),he,map_mul]
    exact map_add f _ _
  · intro a b he
    have hc : a.Coprime p ↔ b.Coprime p := by unfold Nat.Coprime;rw [he.gcd_eq]
    unfold χ
    by_cases h : a.Coprime p
    · have h' := hc.mp h
      have hh' : ZMod.unitOfCoprime a h = ZMod.unitOfCoprime b h' := by
        apply Units.ext
        exact (ZMod.natCast_eq_natCast_iff a b p).mpr he
      rw [dif_pos h,dif_pos h',hh']
    rw [dif_neg h,dif_neg (mt hc.mpr h)]
  intro a
  obtain ⟨b,hb⟩ := ZMod.castHom_surjective hh a
  let u := e.symm (Multiplicative.ofAdd b)
  have hc := ZMod.val_coe_unit_coprime u
  have he : ZMod.unitOfCoprime (u : ZMod p).val hc=u := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val]
  refine ⟨_,hc,?_⟩
  unfold χ
  rw [dif_pos hc,he]
  unfold u
  rw [MulEquiv.apply_symm_apply]
  exact hb

theorem crtRank117 {J : Type*} {p : J → ℕ} (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (a : J → ℕ) (s : Finset J) :
    ∃ n : ℕ, ∀ i ∈ s, n ≡ a i [MOD p i] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert j s hj ih =>
    obtain ⟨b,hb⟩ := ih
    have hc : (p j).Coprime (∏ i ∈ s, p i) := by
      rw [Nat.coprime_prod_right_iff]
      intro i h
      exact (Nat.coprime_primes (hp j) (hp i)).mpr (fun he => hj ((hi he).symm ▸ h))
    obtain ⟨n,h1,h2⟩ := Nat.chineseRemainder hc (a j) b
    refine ⟨n,?_⟩
    intro i h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact h1
    exact (h2.of_dvd (Finset.dvd_prod_of_mem p h)).trans (hb i h)

end Stage117

