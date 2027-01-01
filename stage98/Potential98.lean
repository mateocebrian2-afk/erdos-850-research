import Small98

/-! A single periodic lower bound for all three positions. -/
namespace Stage98
open Stage95
set_option maxHeartbeats 1500000

def potential98 (F M : ℕ) (w : ℕ → ℕ) : Prop :=
  w 1 ≤ 1 ∧ (∀ a b : ℕ, a ≡ b [MOD M] → w a=w b) ∧
   ∀ p : ℕ, p.Prime → p∣F → ∀ a : ℕ, w (p*a) ≤ p*w a

theorem potentialLe98 {F M : ℕ} {w : ℕ → ℕ} (hw : potential98 F M w)
    {a : ℕ} (ha : supported98 F a) : w a ≤ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a=1
    · rw [h]; exact hw.1
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    have hf := ha.2 p hp hd
    obtain ⟨z,rfl⟩ := hd
    have hz : 0<z := Nat.pos_of_mul_pos_left ha.1
    have hl := Nat.mul_lt_mul_of_pos_right hp.one_lt hz
    rw [one_mul] at hl
    have hs : supported98 F z :=
      ⟨hz,fun q hq hqz => ha.2 q hq (dvd_mul_of_dvd_right hqz _)⟩
    exact (hw.2.2 p hp hf z).trans (Nat.mul_le_mul_left _ (ih z hl hs))

private def feasible (F M H z a : ℕ) :=
  (supported98 F a ∧ a ≡ z [MOD M]) ∨ a=H

private theorem existsCost (F M H z : ℕ) : ∃ a, feasible F M H z a :=
  ⟨H,Or.inr rfl⟩

open scoped Classical in
noncomputable def cost98 (F M H z : ℕ) := Nat.find (existsCost F M H z)

private theorem spec (F M H z : ℕ) : feasible F M H z (cost98 F M H z) := by
  classical
  exact Nat.find_spec (existsCost F M H z)

private theorem leCost {F M H z a : ℕ} (h : feasible F M H z a) :
    cost98 F M H z ≤ a := by
  classical
  exact Nat.find_min' (existsCost F M H z) h

theorem costPotential98 (F M H : ℕ) : potential98 F M (cost98 F M H) := by
  have monotone (a b : ℕ) (hab : a ≡ b [MOD M]) :
      cost98 F M H a ≤ cost98 F M H b := by
    apply leCost
    rcases spec F M H b with ⟨hs,he⟩|h
    · exact Or.inl ⟨hs,he.trans hab.symm⟩
    exact Or.inr h
  refine ⟨leCost (Or.inl ⟨⟨by decide,?_⟩,Nat.ModEq.refl _⟩),
    fun a b hab => le_antisymm (monotone a b hab) (monotone b a hab.symm),?_⟩
  · intro p hp hd
    exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  intro p hp hd a
  rcases spec F M H a with ⟨hs,he⟩|h
  · apply leCost
    refine Or.inl ⟨⟨Nat.mul_pos hp.pos hs.1,?_⟩,he.mul_left p⟩
    intro q hq hqa
    exact (hq.dvd_mul.mp hqa).elim (fun h => h.trans hd) (hs.2 q hq)
  rw [h]
  exact (leCost (Or.inr rfl)).trans (Nat.le_mul_of_pos_left H hp.pos)

theorem costWitness98 {F M H z : ℕ} (hz : z<H) (h : cost98 F M H z ≤ z) :
    ∃ a, supported98 F a ∧ a ≡ z [MOD M] ∧ a≤z := by
  rcases spec F M H z with ⟨hs,he⟩|he
  · exact ⟨_,hs,he,h⟩
  omega

end Stage98
