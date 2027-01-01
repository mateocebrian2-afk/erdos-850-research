import Bound98
import Separate98

/-! Synchronization of the three upper-entry sets by one residue. -/
namespace Stage98
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1500000

def joint98 (y F k : ℕ) : Prop :=
  ∃ c : ℕ, ∀ i : ℕ, i≤2 → ∃ u∈fibre98 F (y+i), u ≡ c [MOD k]

theorem memAll98 {i y F u : ℕ} (hi : i≤2) (h : u∈fibre98 F (y+i)) :
    u∈all98 y F := by
  simp only [all98,Finset.mem_union]
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  exact Or.inr h

theorem syncIff98 {y F k : ℕ} (h : separate98 (all98 y F) k) :
    (∃ u, common98 y F u) ↔ joint98 y F k := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,fun i hi => ⟨u,hu i hi,Nat.ModEq.refl _⟩⟩
  rintro ⟨c,hc⟩
  obtain ⟨u,hu,he⟩ := hc 0 (by decide)
  refine ⟨u,?_⟩
  intro i hi
  obtain ⟨v,hv,hf⟩ := hc i hi
  rw [h u (memAll98 (i:=0) (by decide) hu) v (memAll98 hi hv) (he.trans hf.symm)]
  exact hv

theorem jointEscape98 {y k : ℕ} (hj : ¬joint98 y (upperRad95 y) k)
    {x m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  by_contra hn
  have hr : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  have hs : match98 x y := ⟨hx,hxy,matchOfNoEscape96 hxy hr hn⟩
  have hu := toCommon98 hs (radPos98 (hx.trans hxy)) (hm.trans (mul_comm _ _))
  exact hj ⟨m,fun i hi => ⟨m,hu i hi,Nat.ModEq.refl _⟩⟩

theorem cardExact98 (y F : ℕ) :
    ∃ k, primePower98 k ∧ k≤2*((Nat.log 2 (y+2)+1)*(all98 y F).card^2+1) ∧
    separate98 (all98 y F) k := by
  classical
  apply smallSeparator98 (by omega)
  have hl {u b : ℕ} (h : u∈fibre98 F b) : u<b :=
    Finset.mem_range.mp (Finset.mem_filter.mp h).1
  intro u hu
  simp only [all98,Finset.mem_union] at hu
  rcases hu with (h|h)|h <;> have := hl h <;> omega

end Stage98
