import Arithmetic36

namespace Cubic850.N13V
open Real Finset

/-- Instantiation for the original u=9 Diophantine branch. Both widths are
available without any additional hypotheses on the relative sizes of b,d. -/
theorem preparados9 {p q a b c d t H : ℕ} (s : Baja23 p q a b c d t 9)
    (hH : H = 2 ∨ H = 3) :
    let n := c/46
    ∃ (B : ℤ) (e : Index n) (l m : Id n → ℕ) (τ υ : Equiv.Perm (Id n)),
      25000 ≤ 5*n ∧ (B=(q:ℤ) ∨ B=-(q:ℤ)) ∧ (∀ j,l j < H) ∧
      (∀ j,m j < gridHeight 5 (5*n) H) ∧ Function.Injective (fun j => (l j,m j)) ∧
      (matB B t 9 e l m).det ≠ 0 ∧
      (∀ σ,dot e l σ ≤ dot e l τ) ∧ (∀ σ,dot e m υ ≤ dot e m σ) ∧
      (if H=2 then (25.08:ℝ) else 23.25)*(5*n:ℝ)^2*log 2 ≤
        log (|(matBR B t 9 e l m).det| * (q:ℝ)^(dot e l τ)/3^(dot e m υ)) := by
  intro n
  have hc : 234468 < c := by have := s.grande.2; have := s.mil.2.1; omega
  have hk : 25000 ≤ 5*n := by dsimp [n]; omega
  have hc' : 46*n ≤ c := by dsimp [n]; omega
  have hn : 0 < n := by omega
  have htu := s.basic.2.2.1
  obtain ⟨B,hB,ho,hm⟩ := signed20 s.right.symm s.uodd (s.hq.odd_of_ne_two (by have := s.q11;omega))
  obtain ⟨e⟩ := index13V n
  have hB0 : B ≠ 0 := by rcases hB with rfl|rfl <;> simp [s.hq.ne_zero]
  have hBabs : |(B:ℝ)| = (q:ℝ) := by rcases hB with rfl|rfl <;> simp
  have hH0 : 0 < H := by omega
  have hH9 : H ≤ 9 := by omega
  obtain ⟨l,m,hl,hmm,hi,hd⟩ := menorIntBH (H:=H) hB0 htu hH9 hH0 hn e
  obtain ⟨τ,υ,D,hmax,hmin,hD,hmat,habs,hdiv⟩ := normalB27 hB0 hd hH0 hl
  have hodd : Odd (B^((∑ j, l j*(5-1))-dot e l τ)*(-3:ℤ)^(dot e m υ)) :=
    ho.pow.mul ((show Odd (-3:ℤ) by exact ⟨-2,by norm_num⟩).pow)
  have hlo : (if H=2 then (25.08:ℝ) else 23.25)*(5*n:ℝ)^2*log 2 ≤ log |(D:ℝ)| := by
    rcases hH with rfl|rfl
    · simpa using arithmetic9H2 ho hm e l m hk hc' hodd hD hmat hdiv
    · simpa using arithmetic9H3 ho hm e l m hk hc' hodd hD hmat hdiv
  rw [hBabs] at habs
  rw [habs] at hlo
  exact ⟨B,e,l,m,τ,υ,hk,hB,hl,hmm,hi,hd,hmax,hmin,hlo⟩

end Cubic850.N13V
#print axioms Cubic850.N13V.preparados9
