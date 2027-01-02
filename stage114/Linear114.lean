import ScreenGroup114
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Integer dependence in which all coefficients are forced to share
a fixed nonunit divisor. No finite generation of the target is needed. -/
namespace Stage114
set_option maxHeartbeats 1500000

theorem primitive114 {J V : Type*} [Fintype J] [AddCommGroup V] [NoZeroSMulDivisors ℤ V]
    {w : J → V} {a : ℤ} (ha : ¬ a∣1)
    (hd : ∀ c : J → ℤ, ∑ j, c j • w j = 0 → ∀ j, a∣c j) :
    LinearIndependent ℤ w := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  suffices hh : ∀ N : ℕ, ∀ b : J → ℤ, ∑ i, b i • w i = 0 → (b j).natAbs=N → b j=0 from
    hh _ c hc rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro b hb he
    choose d ed using hd b hb
    by_cases hz : a=0
    · simp [ed j,hz]
    have hsum : ∑ i, d i • w i = 0 := by
      have hh : a • (∑ i, d i • w i) = 0 := by
        rw [Finset.smul_sum]
        simpa only [ed,mul_smul] using hb
      exact (smul_eq_zero.mp hh).resolve_left hz
    by_cases h0 : d j=0
    · rw [ed j,h0,mul_zero]
    have h1 : 1<a.natAbs := by
      have hn : a≠1 := by rintro rfl;exact ha (dvd_refl _)
      have hm : a≠-1 := by rintro rfl;exact ha ⟨-1,by decide⟩
      omega
    rw [ed j,Int.natAbs_mul] at he
    have hlt : (d j).natAbs<N := by
      rw [←he]
      exact (one_mul _).symm.trans_lt (Nat.mul_lt_mul_of_pos_right h1 (by omega))
    exact (h0 (ih _ hlt d hsum rfl)).elim

theorem affine114 {J V : Type*} [Fintype J] [AddCommGroup V] [NoZeroSMulDivisors ℤ V]
    (K : J → AddSubgroup V) (P : V →+ ℤ) (w : J → V) (hw : ∀ j, P (w j)=1)
    (hs : ∀ i j, i≠j → w i ∈ K j)
    (hn : ¬∃ x, P x=1 ∧ ∀ j, x∈K j) :
    LinearIndependent ℤ w := by
  classical
  let T := (⨅ j, K j).map P
  obtain ⟨a,ha⟩ := Int.subgroup_cyclic T
  have he (z : ℤ) : a∣z ↔ z∈T := by
    rw [←Int.mem_zmultiples_iff,AddSubgroup.zmultiples_eq_closure,ha]
  have h1 : ¬a∣1 := by
    intro h
    obtain ⟨x,hx,hp⟩ := (he 1).mp h
    exact hn ⟨x,hp,AddSubgroup.mem_iInf.mp hx⟩
  apply primitive114 h1
  intro c hc i
  apply (he (c i)).mpr
  refine ⟨c i • w i,AddSubgroup.mem_iInf.mpr ?_,by rw [map_zsmul,hw,zsmul_eq_mul,mul_one,Int.cast_id]⟩
  intro j
  by_cases hij : i=j
  · subst j
    have ht : (∑ k ∈ Finset.univ.erase i, c k • w k) ∈ K i :=
      (K i).sum_mem fun k hk => (K i).zsmul_mem (hs k i (Finset.mem_erase.mp hk).1) _
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hc
    rw [eq_neg_of_add_eq_zero_left hc]
    exact (K i).neg_mem ht
  exact (K j).zsmul_mem (hs i j hij) _

end Stage114
