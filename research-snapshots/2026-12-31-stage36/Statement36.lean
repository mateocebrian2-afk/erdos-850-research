import Four36
import Sieve36
import Prepared36
import Columns36

namespace Cubic850.N36
open Real

/-- All remaining descending exponents, with the finite sieve bound in
the u=9 branch. This does not exclude other orientations. -/
theorem descending_remainder {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hdb : d < b) :
    u ∈ [3,5,7] ∨ (u=9 ∧ 329≤t ∧ 234468<c) := by
  have hu := cuatro850 h hdb
  have hr := (general23 h).1
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,_,hu3,ho,htu,hx,hy⟩ := h
  rw [hr,pow_one] at hx
  have s : Baja23 p q a b c d t u := ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hdb,hu3,ho,htu,hx,hy⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu ⊢
  rcases hu with h|h|h|rfl
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr ⟨rfl,t_min329 s,by have := s.grande.2;have := s.mil.2.1;omega⟩

/-- A coupled finite-size error bound for the old profile at u=9.
The upper error shrinks along with the scaled t parameter. -/
theorem coupledSize9 {p q a b c d t : ℕ} (sol : Baja23 p q a b c d t 9) :
    let K : ℝ := 5*(c/46:ℕ)
    let T : ℝ := t/K
    let R : ℝ := c/K
    0 < K ∧ 0 < T ∧ 1/K ≤ T/329 ∧ 9.2 ≤ R ∧ R-9.2 < 46*T/329 := by
  intro K T R
  have hc : 234468 < c := by have := sol.grande.2;have := sol.mil.2.1;omega
  have hn : 0 < c/46 := by omega
  have hK : 0 < K := by dsimp [K];positivity
  have ht := t_min329 sol
  have ht' : 329 ≤ (t:ℝ) := by exact_mod_cast ht
  have hcL : (46:ℝ)*(c/46:ℕ) ≤ c := by exact_mod_cast (show 46*(c/46) ≤ c by omega)
  have hcU : (c:ℝ) < 46*((c/46:ℕ)+1) := by exact_mod_cast (show c < 46*(c/46+1) by omega)
  have hT : 0 < T := by dsimp [T];positivity
  have hFin : 1/K ≤ T/329 := by
    dsimp [T]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<329)).mpr
    apply (le_div_iff₀ hK).mpr
    field_simp
    linarith
  refine ⟨hK,hT,hFin,?_,?_⟩
  · dsimp [R]
    apply (le_div_iff₀ hK).mpr
    dsimp [K]
    linarith
  · have H : R-9.2 < 46/K := by
      dsimp [R]
      apply (lt_div_iff₀ hK).mpr
      field_simp
      dsimp [K]
      linarith
    have H' := mul_le_mul_of_nonneg_left hFin (show (0:ℝ)≤46 by norm_num)
    apply H.trans_le
    convert H' using 1 <;> ring

end Cubic850.N36
#print axioms Cubic850.N36.descending_remainder
#print axioms Cubic850.N36.coupledSize9
