import Matrix85
import Mathlib.LinearAlgebra.Vandermonde
namespace Stage85
open Finset Module Polynomial
set_option maxHeartbeats 1300000
variable {n : ℕ} (V : Submodule ℝ (Fin n → ℝ))

private theorem sumMem85 {ι : Type} (s : Finset ι) (f : ι → Fin n → ℝ)
    (h : ∀ i ∈ s, f i ∈ V) : (fun j => ∑ i ∈ s, f i j) ∈ V := by
  convert V.sum_mem h using 1
  ext j
  simp only [Finset.sum_apply]

private theorem chooseMem85 (w : Fin n → ℝ) (x : Fin n → ℕ) (i : ℕ)
    (h : ∀ r ≤ i, (fun j => w j * (x j : ℝ)^r) ∈ V) :
    (fun j => w j * ((x j).choose i : ℝ)) ∈ V := by
  let f := descPochhammer ℝ i
  have he : f.natDegree=i := descPochhammer_natDegree ℝ i
  have hf : (fun j => w j * f.eval (x j:ℝ)) ∈ V := by
    simp_rw [eval_eq_sum_range,he,mul_sum]
    apply sumMem85
    intro r hr
    convert V.smul_mem (f.coeff r) (h r (by have := mem_range.mp hr; omega)) using 1
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  convert V.smul_mem (i.factorial:ℝ)⁻¹ hf using 1
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, f, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hi : (i.factorial:ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  field_simp

private theorem linPower85 (w x y : Fin n → ℝ) (a b : ℝ) {D : ℕ}
    (h : ∀ i k : ℕ, i+k<D → (fun j => w j * x j^i * y j^k) ∈ V)
    (m i k : ℕ) (hd : i+k+m<D) :
    (fun j => w j * x j^i * y j^k * (a*x j+b*y j)^m) ∈ V := by
  induction m generalizing i k with
  | zero => simpa using h i k (by omega)
  | succ m ih =>
    convert V.add_mem (V.smul_mem a (ih (i+1) k (by omega)))
      (V.smul_mem b (ih i (k+1) (by omega))) using 1
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring

/-- The actual truncated rows in both constructions, including common
    column weights w and a row constant c. Take y = 1 and k = 0 for
    the one-variable case, allowing a constant shift in the linear form. -/
theorem truncMem85 (w : Fin n → ℝ) (x y : Fin n → ℕ) (a b c : ℝ)
    {D J i k : ℕ} (hd : i+k+J≤D)
    (h : ∀ r s : ℕ, r+s<D →
      (fun j => w j * (x j:ℝ)^r * (y j:ℝ)^s) ∈ V) :
    (fun j => w j * c * ((x j).choose i : ℝ) * ((y j).choose k : ℝ) *
      ∑ m ∈ range J, (a*x j+b*y j)^m / m.factorial) ∈ V := by
  simp_rw [mul_sum]
  apply sumMem85
  intro m hm
  let z := fun j => w j * (a*x j+b*y j)^m
  have hxy : (fun j => z j * ((x j).choose i : ℝ) * ((y j).choose k : ℝ)) ∈ V := by
    apply chooseMem85
    intro s hs
    have hx : (fun j => z j * (y j:ℝ)^s * ((x j).choose i : ℝ)) ∈ V := by
      apply chooseMem85
      intro r hr
      convert linPower85 V w _ _ a b h m r s (by have := mem_range.mp hm; omega) using 1
      ext j
      dsimp [z]
      ring
    convert hx using 1
    ext j
    ring
  convert V.smul_mem (c/m.factorial) hxy using 1
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, z]
  ring


/-- Weighted monomials in two coordinates, ordered by total degree. -/
theorem plane85 (w : Fin n → ℝ) (x y : Fin n → ℕ) (D : ℕ) :
    ∃ U : Submodule ℝ (Fin n → ℝ), finrank ℝ U ≤ D*(D+1)/2 ∧
      ∀ r s : ℕ, r+s<D → (fun j => w j * (x j:ℝ)^r * (y j:ℝ)^s) ∈ U := by
  let f : (Σ i : Fin (D+1), Fin i.val) → Fin n → ℝ :=
    fun z j => w j * (x j:ℝ)^z.2.val * (y j:ℝ)^(z.1.val-1-z.2.val)
  refine ⟨Submodule.span ℝ (Set.range f), ?_, ?_⟩
  · apply (finrank_range_le_card (R:=ℝ) f).trans
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => i) (D+1),sum_range_id]
    simp [Nat.mul_comm]
  · intro r s h
    apply Submodule.subset_span
    refine ⟨⟨⟨r+s+1,by omega⟩,⟨r,by simp; omega⟩⟩,?_⟩
    ext j
    simp [f]

/-- Setting y to 1 removes the second dimension. -/
theorem line85 (w : Fin n → ℝ) (x : Fin n → ℕ) (D : ℕ) :
    ∃ U : Submodule ℝ (Fin n → ℝ), finrank ℝ U ≤ D ∧
      ∀ r s : ℕ, r+s<D → (fun j => w j * (x j:ℝ)^r * ((1:ℕ):ℝ)^s) ∈ U := by
  let f : Fin D → Fin n → ℝ := fun i j => w j * (x j:ℝ)^i.val
  refine ⟨Submodule.span ℝ (Set.range f), ?_, ?_⟩
  · exact (finrank_range_le_card (R:=ℝ) f).trans (by simp)
  · intro r s h
    apply Submodule.subset_span
    exact ⟨⟨r,by omega⟩, by simp [f]⟩


theorem planeRank85 {h K J : ℕ} (hh : 46≤h) (hj : J=h*K)
    (hn : 2*n=4*h^2*K*(K+1)) (x y : Fin n → ℕ) :
    ∃ U : Submodule ℝ (Fin n → ℝ), 100*finrank ℝ U ≤ 27*n ∧
      ∀ (i k : ℕ) (a b : ℝ), i+k<K →
        (fun j => (((x j).choose i : ℝ) * ((y j).choose k : ℝ)) *
          ∑ m ∈ range J, (a*x j+b*y j)^m / m.factorial) ∈ U := by
  obtain ⟨U,hU,hm⟩ := plane85 (fun _ => 1) x y (K+J)
  refine ⟨U, ?_, ?_⟩
  · have hh' : 100*(h+1)^2 ≤ 27*4*h^2 := by nlinarith
    have hc := Nat.mul_le_mul_right (K*(K+1)) hh'
    have hD : 100*((K+J)*(K+J+1)) ≤ 27*(2*n) := by
      rw [hn,hj]
      nlinarith only [hc, Nat.zero_le (h*h*K), Nat.zero_le (h*K)]
    omega
  · intro i k a b hik
    simpa using truncMem85 U (fun _ => 1) x y a b 1 (i:=i) (k:=k)
      (J:=J) (D:=K+J) (by omega) hm

theorem lineRank85 {W K J : ℕ} (hw : 50≤W) (hj : 4*J=n)
    (hn : n=K*W) (w : Fin n → ℝ) (x : Fin n → ℕ) :
    ∃ U : Submodule ℝ (Fin n → ℝ), 100*finrank ℝ U ≤ 27*n ∧
      ∀ (i : ℕ) (a b c : ℝ), i<K →
        (fun j => w j*c*((x j).choose i : ℝ) *
          ∑ m ∈ range J, (a*x j+b)^m / m.factorial) ∈ U := by
  obtain ⟨U,hU,hm⟩ := line85 w x (K+J)
  refine ⟨U, ?_, ?_⟩
  · have hc := Nat.mul_le_mul_left K hw
    omega
  · intro i a b c hi
    simpa using truncMem85 U w x (fun _ => 1) a b c (i:=i) (k:=0)
      (J:=J) (D:=K+J) (by omega) hm

end Stage85
#print axioms Stage85.truncMem85
#print axioms Stage85.plane85
#print axioms Stage85.line85
#print axioms Stage85.planeRank85
#print axioms Stage85.lineRank85
