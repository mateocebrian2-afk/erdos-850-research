import TwoEntry86
import Line86
import Span85

namespace Stage86
open Stage85 Matrix Finset Real
noncomputable section
set_option maxHeartbeats 2600000
variable {p d M E T h H W R V K N J : ℕ}

private theorem fromEntries86 (G : Narrow85 p d M E T) (hh : h=⌈log d⌉₊)
    (P : TwoParams86 p d M h H W R V K N J) (B : Bases86 p M E T H) (L c : ℝ)
    (hentry : ∀ {r v l i : ℕ}, r<R → v<V → l<W → i<K →
      let n := M*r+B.S*v
      let D := B.yd^r*B.xd^v
      let U := p^(B.j*v)*(B.yn^r*B.xn^v)
      let x := (l:ℝ)*L*((n:ℝ)/M-c)
      let δ := (l:ℝ)*v*B.j*(M*log p-E*log 2-T*log 3)/M
      let b := (D:ℝ)^(W-1)*exp ((l:ℝ)*L*c)*(n.choose i:ℝ)
      (n.choose i:ℝ)*(U:ℝ)^l*(D:ℝ)^(W-1-l)=b*exp (x+δ) ∧
        |b| ≤ exp J ∧ (0≤x ∧ x≤0.07*J) ∧ |δ|≤exp (-3*J)) :
    ∃ (n J : ℕ) (F : Interpolation85 n J), Nonempty (Layers85 p F.C) := by
  let e : Fin N ≃ Fin W × Fin K :=
    blocksEquiv86 _ (Fintype.card_fin K) (P.hn.trans (Nat.mul_comm K W))
  let q : Fin K ≃ Fin R × Fin (200*H) :=
    blocksEquiv86 _ (Fintype.card_fin (200*H)) P.hk
  let n := fun j => lineNode86 B q (e j).1 (e j).2
  let u := fun j => lineLevel86 q (e j).1 (e j).2
  let D := fun j => lineDen86 B q (e j).1 (e j).2
  let U := fun j => p^(B.j*u j)*lineNum86 B q (e j).1 (e j).2
  let l := fun i => W-1-(e i).1.val
  let C := lineC86 B q e
  let w := fun j => (D j:ℝ)^(W-1)
  let b : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    w j*exp ((l i:ℝ)*L*c)*((n j).choose (e i).2.val:ℝ)
  let x : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    (l i:ℝ)*L*((n j:ℝ)/M-c)
  let δ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    (l i:ℝ)*u j*B.j*(M*log p-E*log 2-T*log 3)/M
  have hl (i : Fin N) : l i < W := by
    have := (e i).1.isLt
    unfold l
    omega
  have H' (i j : Fin N) :
      ((n j).choose (e i).2.val:ℝ)*(U j:ℝ)^l i*(D j:ℝ)^(W-1-l i) =
        b i j*exp (x i j+δ i j) ∧
      |b i j| ≤ exp J ∧ (0≤x i j ∧ x i j≤0.07*J) ∧ |δ i j|≤exp (-3*J) :=
    hentry (q (e j).2).1.isLt (lineHeight86 P (e j).1 (q (e j).2).2)
      (hl i) (e i).2.isLt
  obtain ⟨Space,hdim,hrow⟩ := lineRank85 P.wp P.hj P.hn w n
  refine ⟨N,J,⟨C,b,x,δ,Space,P.np,P.jp,P.size,?_,fun i j => (H' i j).2.1,
    fun i j => (H' i j).2.2.1,fun i j => (H' i j).2.2.2,?_,hdim⟩,
    lineLayers86 G hh P B q e⟩
  · intro i j
    rw [← (H' i j).1, show W-1-l i = (e i).1.val by
      have := (e i).1.isLt
      unfold l
      omega]
    simp only [C,lineC86,powers86,Matrix.of_apply,n,U,u,D,l]
    push_cast
    rfl
  · intro i
    convert hrow _ ((l i:ℝ)*L/M) (-((l i:ℝ)*L*c)) (exp ((l i:ℝ)*L*c))
      (e i).2.isLt using 1
    ext j
    simp only [trunc85, Matrix.of_apply, b, x]
    congr 1
    apply sum_congr rfl
    intro m _
    ring


/-- The full short-relation construction, given its two rational bases. -/
theorem buildLine86 (G : Narrow85 p d M E T) (hh : h=⌈log d⌉₊)
    (B : Bases86 p M E T (1000*h)) :
    ∃ (n J : ℕ) (F : Interpolation85 n J), Nonempty (Layers85 p F.C) := by
  let H := 1000*h
  let W := 5*h
  let R := ⌈200*(W:ℝ)*H*log p⌉₊
  let V := W*(200*H)
  let K := R*(200*H)
  let N := K*W
  let J := N/4
  have P : TwoParams86 p d M h H W R V K N J :=
    twoParams86 G hh rfl rfl rfl rfl rfl rfl rfl
  apply fromEntries86 G hh P B (lambda86 B) (center86 B R V)
  intro r v l i hr hv hl hi
  exact twoEntry86 G hh P B hr hv hl hi

end
end Stage86
#print axioms Stage86.buildLine86
