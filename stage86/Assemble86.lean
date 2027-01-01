import Close85

namespace Stage86
open Stage85 Matrix Finset
noncomputable section
set_option maxHeartbeats 1300000
variable {ι : Type} {W n K p : ℕ}

/-- An enumeration of blocks, allowing arbitrary finite row-index types. -/
def blocksEquiv86 (ι : Type) [Fintype ι] (hc : Fintype.card ι = K) (hn : n=W*K) :
    Fin n ≃ Fin W × ι :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hc,hn])

/-- The diagonal block with number k is naturally indexed by ι. -/
private def fiber86 (e : Fin n ≃ Fin W × ι) (k : Fin W) :
    ι ≃ {j : Fin n // (e j).1.val = k.val} where
  toFun i := ⟨e.symm (k,i), by simp⟩
  invFun j := (e j.val).2
  left_inv i := by simp
  right_inv j := by
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext (Fin.ext j.property.symm) rfl

variable [Fintype ι] [DecidableEq ι]


/-- Assemble the arithmetic half of the determinant. Each block may
    have its own interpolation nodes and nonzero column factors. No
    divisibility assumption is needed on entries outside these blocks. -/
theorem assemble86 (hp : p.Prime) (e : Fin n ≃ Fin W × ι) (H : ℕ)
    (v : Fin W → ι → ℕ) (C A : Matrix (Fin n) (Fin n) ℤ)
    (B : Fin W → Matrix ι ι (ZMod p)) (f : Fin W → ι → ZMod p)
    (hlo : ∀ k j, H*k.val ≤ v k j)
    (hhi : ∀ k j, v k j < H*(k.val+1))
    (hshape : ∀ i j, C i j = (p:ℤ)^((W-1-(e i).1.val)*v (e j).1 (e j).2) * A i j)
    (hdiag : ∀ k i j, (A (e.symm (k,i)) (e.symm (k,j)) : ZMod p) = f k j * B k i j)
    (hf : ∀ k j, f k j ≠ 0) (hd : ∀ k, (B k).det ≠ 0) :
    Nonempty (Layers85 p C) := by
  letI : Fact p.Prime := ⟨hp⟩
  let u := fun i => (e i).1.val
  refine ⟨⟨W-1,H,u,(fun j => v (e j).1 (e j).2), A, ?_, ?_, ?_, hshape, ?_⟩⟩
  · intro i
    unfold u
    have := (e i).1.isLt
    omega
  · exact fun j => hlo _ _
  · exact fun j => hhi _ _
  · intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    let k := (e a).1
    let M := (A.map (fun x => (x:ZMod p))).toSquareBlock u k.val
    have he : M.submatrix (fiber86 e k) (fiber86 e k) =
        Matrix.of (fun i j => f k j * B k i j) := by
      ext i j : 1
      exact hdiag k i j
    change M.det ≠ 0
    rw [← Matrix.det_submatrix_equiv_self (fiber86 e k) M,he,Matrix.det_mul_row]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hf k j)) (hd k)


/-- The two determinant constructions share this integer matrix.
    At column (k,j), the reduced rational has numerator p^v*z and
    denominator d. In the three-logarithm case d = 1. -/
def powers86 (p : ℕ) (e : Fin n ≃ Fin W × ι)
    (v z d : Fin W → ι → ℕ) (B : Fin W → Matrix ι ι ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    (B (e j).1 (e i).2 (e j).2 : ℤ) *
    ((p:ℤ)^v (e j).1 (e j).2 * (z (e j).1 (e j).2:ℤ))^(W-1-(e i).1.val) *
    (d (e j).1 (e j).2:ℤ)^(e i).1.val

theorem powerLayers86 (hp : p.Prime) (e : Fin n ≃ Fin W × ι) (H : ℕ)
    (v z d : Fin W → ι → ℕ) (B : Fin W → Matrix ι ι ℕ)
    (hlo : ∀ k j, H*k.val ≤ v k j)
    (hhi : ∀ k j, v k j < H*(k.val+1))
    (hz : ∀ k j, (z k j : ZMod p) ≠ 0) (hd : ∀ k j, (d k j : ZMod p) ≠ 0)
    (hB : ∀ k, ((B k).map (fun x => (x:ZMod p))).det ≠ 0) :
    Nonempty (Layers85 p (powers86 p e v z d B)) := by
  letI : Fact p.Prime := ⟨hp⟩
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    ((z (e j).1 (e j).2:ℤ)^(W-1-(e i).1.val) * (d (e j).1 (e j).2:ℤ)^(e i).1.val) *
      (B (e j).1 (e i).2 (e j).2 : ℤ)
  let f : Fin W → ι → ZMod p := fun k j =>
    (z k j : ZMod p)^(W-1-k.val) * (d k j : ZMod p)^k.val
  refine assemble86 hp e H v _ A (fun k => (B k).map (fun x => (x:ZMod p))) f
    hlo hhi ?_ ?_ ?_ hB
  · intro i j
    simp only [powers86, A, Matrix.of_apply, mul_pow, ← pow_mul]
    rw [Nat.mul_comm (W-1-(e i).1.val)]
    ring
  · intro k i j
    simp [A, f]
  · exact fun k j => mul_ne_zero (pow_ne_zero _ (hz k j)) (pow_ne_zero _ (hd k j))

end
end Stage86
#print axioms Stage86.assemble86
#print axioms Stage86.powerLayers86
