import CoreGroup114
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Finite

/-! A common exponent vector in a direct product. -/
namespace Stage114
variable {ι G H : Type*} [Fintype ι] [CommGroup G] [CommGroup H]

private theorem spanGroup114 (x : ι → G) (a : G) :
    a ∈ sourceGroup114 x ↔ ∃ e : ι → ℤ, ∏ i, (x i)^(e i) = a := by
  classical
  constructor
  · intro ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      refine ⟨fun j => if j=i then 1 else 0,?_⟩
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      simp
    | one => exact ⟨fun _ => 0,by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨e,he⟩ := ha
      obtain ⟨d,hd⟩ := hb
      exact ⟨fun j => e j+d j,by simp only [zpow_add,Finset.prod_mul_distrib,he,hd]⟩
    | inv a _ ha =>
      obtain ⟨e,he⟩ := ha
      exact ⟨fun j => -e j,by simp only [zpow_neg,Finset.prod_inv_distrib,he]⟩
  rintro ⟨e,rfl⟩
  apply Subgroup.prod_mem
  intro i _
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (k:=Set.range x) ⟨i,rfl⟩) _

/-- All source and target factors, including coordinates of product groups,
use the same signed exponent at each generator. -/
theorem signedGroup114 (x : ι → G) (y : ι → H) (a : G) (b : H) :
    (a,b) ∈ jointGroup114 x y ↔
      ∃ e : ι → ℤ, (∏ i, (x i)^(e i)) = a ∧ (∏ i, (y i)^(e i)) = b := by
  rw [show jointGroup114 x y = sourceGroup114 (fun i => (x i,y i)) from rfl,spanGroup114]
  apply exists_congr
  intro e
  rw [←Prod.mk.injEq,prod_mk_prod]
  rfl

/-- For finite groups strict positivity and arbitrarily large individual
lower bounds do not change joint realizability. -/
theorem positiveGroup114 [Finite G] [Finite H] (x : ι → G) (y : ι → H)
    (a : G) (b : H) (B : ι → ℕ) :
    (a,b) ∈ jointGroup114 x y ↔
      ∃ e : ι → ℕ, (∀ i, B i < e i) ∧
        (∏ i, (x i)^(e i)) = a ∧ (∏ i, (y i)^(e i)) = b := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := (spanGroup114 (fun i => (x i,y i)) (a,b)).mp h
    have hc (i : ι) : ∃ t : ℕ, B i < t ∧ (x i,y i)^t=(x i,y i)^(d i) := by
      let g := (x i,y i)
      obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp
        (mem_powers_iff_mem_zpowers.mpr (Subgroup.zpow_mem_zpowers g (d i)))
      refine ⟨k+orderOf g*(B i+1),?_,?_⟩
      · have := Nat.le_mul_of_pos_left (B i+1) (orderOf_pos g)
        exact this.trans (Nat.le_add_left _ _)
      change g^(k+orderOf g*(B i+1))=g^(d i)
      rw [pow_add,pow_mul,pow_orderOf_eq_one,one_pow,mul_one,hk]
    choose e he he' using hc
    refine ⟨e,he,?_⟩
    rw [←Prod.mk.injEq,prod_mk_prod]
    exact (Finset.prod_congr rfl (fun i _ => he' i)).trans hd
  rintro ⟨e,_,h1,h2⟩
  apply (signedGroup114 x y a b).mpr
  exact ⟨fun i => e i,by simpa only [zpow_natCast] using h1,by simpa only [zpow_natCast] using h2⟩

end Stage114
