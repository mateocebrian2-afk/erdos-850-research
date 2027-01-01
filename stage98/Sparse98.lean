import Dual98

/-! A finite list in place of a table with F*k entries. -/
namespace Stage98
open Stage95
set_option maxHeartbeats 1500000

def closed98 (F M H : ℕ) (S : Finset ℕ) : Prop :=
  1∈S ∧ (∀ a∈S, 0<a ∧ a<H) ∧
  ∀ a∈S, ∀ p : ℕ, p.Prime → p∣F → p*a<H → ∃ b∈S, b≤p*a ∧ b ≡ p*a [MOD M]

def barred98 (y F k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ c : ℕ, 0<c → c≤k → F*c<y →
    ∃ i : ℕ, i≤2 ∧ ∀ a∈S, a≤y+i-F*c → ¬a ≡ y+i-F*c [MOD F*k]

private def inClass (S : Finset ℕ) (M H z a : ℕ) :=
  (a∈S ∧ a ≡ z [MOD M]) ∨ a=H

private theorem nonempty (S : Finset ℕ) (M H z : ℕ) : ∃ a, inClass S M H z a :=
  ⟨H,Or.inr rfl⟩

open scoped Classical in
noncomputable def entry98 (S : Finset ℕ) (M H z : ℕ) := Nat.find (nonempty S M H z)

private theorem spec (S : Finset ℕ) (M H z : ℕ) : inClass S M H z (entry98 S M H z) := by
  classical
  exact Nat.find_spec (nonempty S M H z)

private theorem bound {S : Finset ℕ} {M H z a : ℕ} (h : inClass S M H z a) :
    entry98 S M H z ≤ a := by
  classical
  exact Nat.find_min' (nonempty S M H z) h

theorem closedPotential98 {F M H : ℕ} {S : Finset ℕ} (hs : closed98 F M H S) :
    potential98 F M (entry98 S M H) := by
  have monotone (a b : ℕ) (hab : a ≡ b [MOD M]) :
      entry98 S M H a ≤ entry98 S M H b := by
    apply bound
    rcases spec S M H b with ⟨ht,he⟩|h
    · exact Or.inl ⟨ht,he.trans hab.symm⟩
    exact Or.inr h
  refine ⟨bound (Or.inl ⟨hs.1,Nat.ModEq.refl _⟩),
    fun a b hab => le_antisymm (monotone a b hab) (monotone b a hab.symm),?_⟩
  intro p hp hd a
  by_cases h : p*entry98 S M H a < H
  · rcases spec S M H a with ⟨ht,he⟩|ha
    · obtain ⟨b,hb,hl,hc⟩ := hs.2.2 _ ht p hp hd h
      exact (bound (Or.inl ⟨hb,hc.trans (he.mul_left p)⟩)).trans hl
    rw [ha] at h
    exact (not_lt_of_ge (Nat.le_mul_of_pos_left H hp.pos) h).elim
  exact (bound (Or.inr rfl)).trans (le_of_not_gt h)

theorem sparseBlocks98 {y F k : ℕ} {S : Finset ℕ} (hb : barred98 y F k S) :
    blocks98 y F k (entry98 S (F*k) (y+3)) := by
  intro c hc hck hfy
  obtain ⟨i,hi,ha⟩ := hb c hc hck hfy
  refine ⟨i,hi,?_⟩
  by_contra! h
  rcases spec S (F*k) (y+3) (y+i-F*c) with ⟨ht,he⟩|hz
  · exact ha _ ht h he
  omega

theorem sparseEscape98 {y k : ℕ} {S : Finset ℕ} (hk : 0<k)
    (hs : closed98 (upperRad95 y) (upperRad95 y*k) (y+3) S)
    (hb : barred98 y (upperRad95 y) k S)
    {x m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  certificateEscape98 hk (closedPotential98 hs) (sparseBlocks98 hb) hx hxy hm

end Stage98
