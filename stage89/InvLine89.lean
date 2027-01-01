import InvBase89
import Close86
import InvTwoParams89
import InvTwoEntry89

namespace Stage89
/- The short-relation construction with a variable gcd. Adapted from Line86 and BuildLine86. -/
open Real Stage85 Stage86
set_option maxHeartbeats 2300000

section
open Stage86
open Stage85 Matrix Finset Real
noncomputable section
set_option maxHeartbeats 1800000
variable {p d M E T h H W R V K N J : ℕ}

def invLineLevel89 (q : Fin K ≃ Fin R × Fin (200*H)) (k : Fin W) (j : Fin K) : ℕ :=
  200*H*k.val + (q j).2.val

def invLineNode89 (B : InvBases89 p M E T H) (q : Fin K ≃ Fin R × Fin (200*H))
    (k : Fin W) (j : Fin K) : ℕ :=
  M*(q j).1.val+B.S*invLineLevel89 q k j

def invLineNum89 (B : InvBases89 p M E T H) (q : Fin K ≃ Fin R × Fin (200*H))
    (k : Fin W) (j : Fin K) : ℕ :=
  B.yn^(q j).1.val*B.xn^invLineLevel89 q k j

def invLineDen89 (B : InvBases89 p M E T H) (q : Fin K ≃ Fin R × Fin (200*H))
    (k : Fin W) (j : Fin K) : ℕ :=
  B.yd^(q j).1.val*B.xd^invLineLevel89 q k j

def invLineC89 (B : InvBases89 p M E T H) (q : Fin K ≃ Fin R × Fin (200*H))
    (e : Fin N ≃ Fin W × Fin K) : Matrix (Fin N) (Fin N) ℤ :=
  powers86 p e (fun k j => B.j*invLineLevel89 q k j)
    (invLineNum89 B q) (invLineDen89 B q)
    (fun k => Matrix.of fun i j => (invLineNode89 B q k j).choose i.val)

/-- At the prescribed node spacing, each diagonal block is a binomial
    Vandermonde matrix up to nonzero powers of the numerator and denominator. -/
theorem invLineLayers89 (G : Narrow89 p d M E T) (hh : h=⌈log d⌉₊)
    (P : TwoParams86 p d M h H W R V K N J) (B : InvBases89 p M E T H)
    (q : Fin K ≃ Fin R × Fin (200*H)) (e : Fin N ≃ Fin W × Fin K) :
    Nonempty (Layers85 p (invLineC89 B q e)) := by
  letI : Fact p.Prime := ⟨G.hp⟩
  have hS : (B.S:ℝ) ≤ 1.46*M*log p :=
    B.hS.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right B.hc' (Nat.cast_nonneg _)) (by linarith only [G.hpL]))
  have hgap : Nat.gcd M B.S * (200*H)<M := by
    apply (Nat.mul_le_mul_right (200*H) B.hg).trans_lt
    rw [show Nat.gcd M (Nat.gcd E T)*H*(200*H) = Nat.gcd M (Nat.gcd E T)*(200*H^2) by ring,P.hH,hh]
    exact invSeparation89 G
  apply powerLayers86 G.hp e (B.j*(200*H))
  · intro k j
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · intro k j
    rw [mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ B.hj
    unfold invLineLevel89
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_lt_add_left (q j).2.isLt _
  · intro k j
    unfold invLineNum89
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact mul_ne_zero (pow_ne_zero _ B.hyn) (pow_ne_zero _ B.hxn)
  · intro k j
    unfold invLineDen89
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact mul_ne_zero (pow_ne_zero _ B.hyd) (pow_ne_zero _ B.hxd)
  · intro k
    have hu (r : Fin R) (v : Fin (200*H)) :
        M*r.val + B.S*(200*H*k.val+v.val)<p :=
      P.nodes hS r.isLt (lineHeight86 P k v)
    exact binom85 G.hp (invLineNode89 B q k) ((blockNodesMod85 _ hgap hu).comp q.injective)

end

end
section
open Stage86
open Stage85 Matrix Finset Real
noncomputable section
set_option maxHeartbeats 2600000
variable {p d M E T h H W R V K N J : ℕ}

private theorem fromEntries86 (G : Narrow89 p d M E T) (hh : h=⌈log d⌉₊)
    (P : TwoParams86 p d M h H W R V K N J) (B : InvBases89 p M E T H) (L c : ℝ)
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
  let n := fun j => invLineNode89 B q (e j).1 (e j).2
  let u := fun j => invLineLevel89 q (e j).1 (e j).2
  let D := fun j => invLineDen89 B q (e j).1 (e j).2
  let U := fun j => p^(B.j*u j)*invLineNum89 B q (e j).1 (e j).2
  let l := fun i => W-1-(e i).1.val
  let C := invLineC89 B q e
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
    invLineLayers89 G hh P B q e⟩
  · intro i j
    rw [← (H' i j).1, show W-1-l i = (e i).1.val by
      have := (e i).1.isLt
      unfold l
      omega]
    simp only [C,invLineC89,powers86,Matrix.of_apply,n,U,u,D,l]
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
theorem invBuildLine89 (G : Narrow89 p d M E T) (hh : h=⌈log d⌉₊)
    (B : InvBases89 p M E T (1000*h)) :
    ∃ (n J : ℕ) (F : Interpolation85 n J), Nonempty (Layers85 p F.C) := by
  let H := 1000*h
  let W := 5*h
  let R := ⌈200*(W:ℝ)*H*log p⌉₊
  let V := W*(200*H)
  let K := R*(200*H)
  let N := K*W
  let J := N/4
  have P : TwoParams86 p d M h H W R V K N J :=
    invTwoParams89 G hh rfl rfl rfl rfl rfl rfl rfl
  apply fromEntries86 G hh P B (invLambda89 B) (invCenter89 B R V)
  intro r v l i hr hv hl hi
  exact invTwoEntry89 G hh P B hr hv hl hi

end

end

end Stage89
