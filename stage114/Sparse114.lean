import Helly114

/-! Local-to-global test for vectors of exponents, with arbitrary finite
lists of coordinates and arbitrary abelian targets, finite or infinite. -/
namespace Stage114
set_option maxHeartbeats 1500000

def kernel114 {ι G : Type*} [Fintype ι] [CommGroup G]
    (x : ι → G) (a : G) : AddSubgroup ((ι → ℤ) × ℤ) where
  carrier := {z | ∏ i, (x i)^(z.1 i) = a^z.2}
  zero_mem' := by simp
  add_mem' := by
    intro b c hb hc
    change ∏ i, (x i)^(b.1 i) = a^b.2 at hb
    change ∏ i, (x i)^(c.1 i) = a^c.2 at hc
    simp only [Set.mem_setOf,Prod.fst_add,Pi.add_apply,Prod.snd_add,zpow_add,
      Finset.prod_mul_distrib,hb,hc]
  neg_mem' := by
    intro b hb
    change ∏ i, (x i)^(b.1 i) = a^b.2 at hb
    simp only [Set.mem_setOf,Prod.fst_neg,Pi.neg_apply,Prod.snd_neg,zpow_neg,
      Finset.prod_inv_distrib,hb]

theorem sparse114 {ι J : Type*} [Fintype ι] {G : J → Type*} [∀ j, CommGroup (G j)]
    (x : ∀ j, ι → G j) (a : ∀ j, G j) (s : Finset J) :
    (∃ e : ι → ℤ, ∀ j ∈ s, ∏ i, (x j i)^(e i) = a j) ↔
    ∀ t : Finset J, t⊆s → t.card≤Fintype.card ι+1 →
      ∃ e : ι → ℤ, ∀ j ∈ t, ∏ i, (x j i)^(e i) = a j := by
  constructor
  · rintro ⟨e,he⟩ t ht _
    exact ⟨e,fun j hj => he j (ht hj)⟩
  intro h
  by_contra hn
  have hn' : ¬∃ e : ι → ℤ, ∀ j ∈ s, (e,(1:ℤ))∈kernel114 (x j) (a j) := by
    rintro ⟨e,he⟩
    exact hn ⟨e,fun j hj => by simpa [kernel114] using he j hj⟩
  obtain ⟨t,ht,hc,hbad⟩ := small114 (fun j => kernel114 (x j) (a j)) s hn'
  obtain ⟨e,he⟩ := h t ht hc
  exact hbad ⟨e,fun j hj => by simpa [kernel114] using he j hj⟩

end Stage114
