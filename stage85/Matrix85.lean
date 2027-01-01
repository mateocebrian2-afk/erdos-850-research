import Rank85
namespace Stage85
open Matrix Real Finset Module
set_option maxHeartbeats 1500000

/-- Truncated real evaluations. The row space is the only dimension
    input, so it can also be supplied by a univariate construction. -/
noncomputable def trunc85 {n : ℕ} (J : ℕ)
    (b x : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => b i j * ∑ k ∈ Finset.range J, (x i j)^k/k.factorial

/-- Sufficient conditions for a logarithmic determinant argument.
    This is data for the abstract lemma, not an asserted existence result. -/
structure Interpolation85 (n J : ℕ) where
  C : Matrix (Fin n) (Fin n) ℤ
  b : Matrix (Fin n) (Fin n) ℝ
  x : Matrix (Fin n) (Fin n) ℝ
  δ : Matrix (Fin n) (Fin n) ℝ
  V : Submodule ℝ (Fin n → ℝ)
  hn : 0<n
  hJ : 100≤J
  size : log n+1 ≤ 0.1*J
  split : ∀ i j, (C i j:ℝ) = b i j * exp (x i j+δ i j)
  fac : ∀ i j, |b i j| ≤ exp J
  base : ∀ i j, 0≤x i j ∧ x i j≤0.07*J
  pert : ∀ i j, |δ i j|≤exp (-3*J)
  approx : ∀ i, trunc85 J b x i ∈ V
  dim : 100*finrank ℝ V ≤ 27*n

/-- Both branches of the paper argument end here, once the construction
    of the relevant interpolation data and the nonzero minor is supplied. -/
theorem singular85 {n J : ℕ} (H : Interpolation85 n J) : H.C.det = 0 := by
  let A := trunc85 J H.b H.x
  let D : Matrix (Fin n) (Fin n) ℝ := H.C.map (fun v => (v:ℝ))
  have hJ : 0<(J:ℝ) := by exact_mod_cast (show 0<J by have := H.hJ;omega)
  have he (i j : Fin n) := taylorAbs85 H.hJ (H.base i j).1 (H.base i j).2 (H.pert i j)
  have ha (i j : Fin n) : |A i j| ≤ exp (1.07*J) := by
    obtain ⟨_,hpos,hub⟩ := he i j
    rw [show (1.07:ℝ)*J=J+0.07*J by ring,exp_add]
    simp only [A,trunc85,of_apply,abs_mul,abs_of_nonneg hpos]
    exact mul_le_mul (H.fac i j) hub hpos (exp_pos _).le
  have hb (i j : Fin n) : |(D-A) i j| ≤ exp (-0.55*J) := by
    rw [show (-0.55:ℝ)*J=J+ -1.55*J by ring,exp_add]
    simp only [D,A,trunc85,of_apply,sub_apply,map_apply,H.split,←mul_sub,abs_mul]
    exact mul_le_mul (H.fac i j) (he i j).1 (abs_nonneg _) (exp_pos _).le
  have ht := lowRank85 H.hn J hJ H.size A (D-A) H.V H.approx H.dim ha hb
  rw [add_sub_cancel] at ht
  have hcast : ((H.C.det:ℤ):ℝ) = D.det := by rw [Int.cast_det]
  rw [←hcast,←Int.cast_abs] at ht
  have hsmall : |H.C.det|<1 := by exact_mod_cast ht
  by_contra hn
  have := abs_pos.mpr hn
  omega

end Stage85
#print axioms Stage85.singular85
