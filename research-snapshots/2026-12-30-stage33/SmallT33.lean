import Shift33
namespace Cubic850.N32.Revision33
open Real
/-- In a hypothetical descending u=15 solution, the ternary square gap
and the already certified lower bounds p>2^26 and d≥5 force t≥181. -/
theorem t_min15 {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) : 181 ≤ t := by
  obtain ⟨_,_,_,_,_,_,_,_,hs,_⟩ := sol.basic
  have hp := sol.umbral.1
  have hd := sol.d5
  have h : 3^82 < 3^((t-15)/2) := calc
    3^82 < (2:ℕ)^130 := by decide
    _ = (2^26)^5 := by decide
    _ ≤ p^5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ p^d := Nat.pow_le_pow_right (by omega) hd
    _ < _ := hs
  have H := (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<3)).mp h
  omega

/-- Finite-size losses and the actual c/K budget both shrink with T=t/K.
This coupling is useful in the limit T→0; neither error needs to be
bounded by a fixed constant there. -/
theorem smallT_coupling {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 15) :
    let K : ℝ := 100*(c/1169:ℕ)
    let T : ℝ := t/K
    let R : ℝ := c/K
    0 < K ∧ 0 < T ∧ 1/K ≤ T/181 ∧ 11.69 ≤ R ∧ R-11.69 < 1169*T/181 := by
  intro K T R
  have hc : 390780 < c := by have := sol.grande.2;have := sol.mil.2.1;omega
  have hn : 334 ≤ c/1169 := by omega
  have hK : 0 < K := by
    dsimp [K]
    have hn' : 0 < (c/1169:ℕ) := by omega
    positivity
  have ht := t_min15 sol
  have ht' : 181 ≤ (t:ℝ) := by exact_mod_cast ht
  have hcL : (1169:ℝ)*(c/1169:ℕ) ≤ c := by exact_mod_cast (show 1169*(c/1169) ≤ c by omega)
  have hcU : (c:ℝ) < 1169*((c/1169:ℕ)+1) := by exact_mod_cast (show c < 1169*(c/1169+1) by omega)
  have hT : 0 < T := by dsimp [T];positivity
  have hFin : 1/K ≤ T/181 := by
    dsimp [T]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<181)).mpr
    apply (le_div_iff₀ hK).mpr
    field_simp
    linarith
  refine ⟨hK,hT,hFin,?_,?_⟩
  · dsimp [R]
    apply (le_div_iff₀ hK).mpr
    dsimp [K]
    linarith
  · have H : R-11.69 < 1169/K := by
      dsimp [R]
      apply (lt_div_iff₀ hK).mpr
      field_simp
      dsimp [K]
      linarith
    have H' := mul_le_mul_of_nonneg_left hFin (by norm_num : (0:ℝ)≤1169)
    apply H.trans_le
    convert H' using 1 <;> ring

end Cubic850.N32.Revision33
#print axioms Cubic850.N32.Revision33.t_min15
#print axioms Cubic850.N32.Revision33.smallT_coupling
