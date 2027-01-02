import Sparse114

/-! Compact certificates persist for finite groups when each exponent
has its own lower bound. -/
namespace Stage114
set_option maxHeartbeats 1500000

theorem bounded114 {ι J : Type*} [Fintype ι] {G : J → Type*} [∀ j, CommGroup (G j)]
    [∀ j, Finite (G j)] (x : ∀ j, ι → G j) (a : ∀ j, G j) (s : Finset J) (B : ι → ℕ) :
    (∃ e : ι → ℤ, ∀ j ∈ s, ∏ i, (x j i)^(e i) = a j) ↔
      ∃ e : ι → ℕ, (∀ i, B i < e i) ∧ ∀ j ∈ s, ∏ i, (x j i)^(e i) = a j := by
  classical
  let F : ι → (∀ j : ↥s, G j.val) := fun i j => x j.val i
  let A : ∀ j : ↥s, G j.val := fun j => a j.val
  constructor
  · rintro ⟨e,he⟩
    have hh : ∏ i, (F i)^(e i) = A := by
      funext j
      simpa only [Finset.prod_apply,Pi.pow_apply] using he j.val j.property
    obtain ⟨d,hd,hd',_⟩ := (positiveGroup114 F F A A B).mp
      ((signedGroup114 F F A A).mpr ⟨e,hh,hh⟩)
    refine ⟨d,hd,fun j hj => ?_⟩
    simpa only [Finset.prod_apply,Pi.pow_apply] using congrFun hd' ⟨j,hj⟩
  rintro ⟨e,_,he⟩
  exact ⟨fun i => e i,fun j hj => by simpa only [zpow_natCast] using he j hj⟩

theorem positiveSparse114 {ι J : Type*} [Fintype ι] {G : J → Type*} [∀ j, CommGroup (G j)]
    [∀ j, Finite (G j)] (x : ∀ j, ι → G j) (a : ∀ j, G j) (s : Finset J) (B : ι → ℕ) :
    (∃ e : ι → ℕ, (∀ i, B i < e i) ∧ ∀ j ∈ s, ∏ i, (x j i)^(e i) = a j) ↔
      ∀ t : Finset J, t⊆s → t.card≤Fintype.card ι+1 →
        ∃ e : ι → ℕ, (∀ i, B i < e i) ∧ ∀ j ∈ t, ∏ i, (x j i)^(e i) = a j := by
  simp only [←bounded114 x a _ B]
  exact sparse114 x a s

end Stage114
