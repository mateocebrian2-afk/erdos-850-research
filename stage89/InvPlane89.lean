import InvBase89
import Close86
import InvGrid89
import InvParams89
import InvEntry89

namespace Stage89
/- Use the variable spacing bound in the polynomial interpolation argument of Interp86, Pick86, BuildPlane86 and Long86. -/
open Real Stage85 Stage86
set_option maxHeartbeats 2300000

section
open Finset MvPolynomial Stage85
set_option maxHeartbeats 1500000
variable {p d M E T h K I V W : ℕ}
/-- The sumset of the projected grid separates polynomials, unless
    the exponents satisfy the short integer relation. -/
theorem invInterpolate89 (H : Narrow89 p d M E T)
    (P : Params86 p d M E T h K I V W) (hh : h=⌈Real.log d⌉₊)
    (hv : V=100000*h^2) (hn : ¬Short86 M E T h)
    (f : MvPolynomial (Fin 2) (ZMod p)) (hd : f.totalDegree<K)
    (hf : ∀ i j : Grid86 I V, eval (point86 p M E T i + point86 p M E T j) f=0) :
    f=0 := by
  by_contra ht
  have hi := P.imin
  have hmin := P.hmin
  have hz : ∃ t : Grid86 I V, point86 p M E T t = 0 := by
    refine ⟨(⟨0,by omega⟩,⟨0,by omega⟩,⟨0,by rw [hv]; have : 0<h := (by omega); positivity⟩),?_⟩
    ext i
    fin_cases i <;> simp [point86]
  have hinj : Function.Injective (point86 (I:=I) (V:=V) p M E T) := by
    intro x y he
    apply invPlaneNodes89 H (hv.trans (by rw [hh])) P.hx P.hy
    exact Prod.ext (congrFun he 0) (congrFun he 1)
  have hc : Fintype.card (Grid86 I V) = I^2*V := by
    simp [Grid86,sq,mul_assoc]
  obtain ⟨S,hs,a,b,c,hab,hl⟩ := sumLine86 H.hp P.kmax.le _ hinj hz
    (by rw [hc];exact P.card) ht hd hf
  rw [hc] at hs
  have hb : I*V ≤ S.card*(300*h) := by
    apply le_of_mul_le_mul_left _ (show 0<I by omega)
    rw [←mul_assoc,←sq]
    exact hs.le.trans ((Nat.mul_le_mul_right S.card P.kmul).trans_eq (by ring))
  have hi2 : 2*I^2<p := by
    have := P.big
    have := H.hm
    nlinarith
  apply hn
  apply dense86 H.hp S hb hi hv hmin H.hm P.mmax hi2 P.big a b c hab
  intro i hi
  simpa [point86] using hl i hi

end
section
open Stage86
open Finset MvPolynomial Stage85
set_option maxHeartbeats 1500000
variable {p d M E T h K I V W : ℕ}

/-- Re-select the minor after translation. The block choices do not
    need the same column enumeration. -/
theorem invPick89 (H : Narrow89 p d M E T)
    (P : Params86 p d M E T h K I V W) (hh : h=⌈Real.log d⌉₊)
    (hv : V=100000*h^2) (hn : ¬Short86 M E T h) (k : Fin W) :
    ∃ r s v : Row86 K → ℕ,
      (∀ j, r j<2*I) ∧ (∀ j, s j<2*I) ∧
      (∀ j, 2*V*k.val ≤ v j) ∧ (∀ j, v j < 2*V*(k.val+1)) ∧
      (Matrix.of fun i j : Row86 K =>
        ((M*r j+E*v j).choose i.r : ZMod p) *
        ((M*s j+T*v j).choose i.s : ZMod p)).det ≠ 0 := by
  letI : Fact p.Prime := ⟨H.hp⟩
  let r := fun t : Grid86 I V × Grid86 I V => t.1.1.val+t.2.1.val
  let s := fun t : Grid86 I V × Grid86 I V => t.1.2.1.val+t.2.2.1.val
  let v := fun t : Grid86 I V × Grid86 I V => t.1.2.2.val+t.2.2.2.val+2*V*k.val
  let x := fun t => M*r t+E*v t
  let y := fun t => M*s t+T*v t
  let z : Fin 2 → ZMod p := ![↑(E*(2*V*k.val)),↑(T*(2*V*k.val))]
  have he (f : MvPolynomial (Fin 2) (ZMod p)) (hd : f.totalDegree < K)
      (hf : ∀ t, eval ![(x t : ZMod p), (y t : ZMod p)] f=0) : f=0 := by
    have hu : shift86 z f = 0 := by
      apply invInterpolate89 H P hh hv hn _ ((degreeShift86 _ _).trans_lt hd)
      intro a b
      rw [evalShift86]
      have he : point86 p M E T a + point86 p M E T b + z =
          ![(x (a,b) : ZMod p), (y (a,b) : ZMod p)] := by
        ext i
        fin_cases i <;> simp [point86,z,x,y,r,s,v] <;> ring
      rw [he]
      exact hf _
    rw [←cancelShift86 z f,hu,map_zero]
  obtain ⟨e,_,hB⟩ := minor86 H.hp P.kmin P.kmax x y he
  refine ⟨r ∘ e,s ∘ e,v ∘ e,?_,?_,?_,?_,hB⟩
  · intro j; dsimp [r]; omega
  · intro j; dsimp [s]; omega
  · intro j; dsimp [v]; omega
  · intro j; dsimp [v]; rw [Nat.mul_add,Nat.mul_one]; omega

end
section
open Stage86
open Stage85 Matrix Finset Real
noncomputable section
set_option maxHeartbeats 2600000
variable {W K p d M E T h I V : ℕ}

/-- A certificate for the bivariate construction once a good binomial
    evaluation minor has been selected in each block. -/
theorem invBuildPlane89 (H : Narrow89 p d M E T) (hh : h=⌈log d⌉₊)
    (hk : K=⌈200000000*(h:ℝ)^5*log p⌉₊) (hv : V=100000*h^2)
    (hw : W=4*h^2) (P : Params86 p d M E T h K I V W)
    (r s v : Fin W → Row86 K → ℕ)
    (hr : ∀ k j, r k j < 2*I) (hs : ∀ k j, s k j < 2*I)
    (hlo : ∀ k j, 2*V*k.val ≤ v k j) (hhi : ∀ k j, v k j < 2*V*(k.val+1))
    (hB : ∀ k, (Matrix.of fun i j : Row86 K =>
      ((M*r k j+E*v k j).choose i.r : ZMod p) *
      ((M*s k j+T*v k j).choose i.s : ZMod p)).det ≠ 0) :
    ∃ (n J : ℕ) (F : Interpolation85 n J), Nonempty (Layers85 p F.C) := by
  let n := W*(K*(K+1)/2)
  let J := h*K
  let e : Fin n ≃ Fin W × Row86 K := blocksEquiv86 _ (cardRow86 K) rfl
  let X := fun k j => M*r k j+E*v k j
  let Y := fun k j => M*s k j+T*v k j
  let x := fun j => X (e j).1 (e j).2
  let y := fun j => Y (e j).1 (e j).2
  let u := fun j => v (e j).1 (e j).2
  let l := fun i => W-1-(e i).1.val
  let C := planeC86 p e r s v X Y
  let b : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    ((x j).choose (e i).2.r : ℝ) * ((y j).choose (e i).2.s : ℝ)
  let a : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (l i:ℝ)*(x j*log 2+y j*log 3)/M
  let δ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (l i:ℝ)*u j*(M*log p-E*log 2-T*log 3)/M
  have hn : 2*n=W*K*(K+1) := by
    have hc : 2*(K*(K+1)/2)=K*(K+1) := by
      have hh := Nat.even_mul_succ_self K
      exact Nat.mul_div_cancel' hh.two_dvd
    unfold n
    rw [mul_left_comm,hc]
    ring
  obtain ⟨hn0,hj,hsize⟩ := size86 P hw (J:=J) rfl hn
  have hl (i : Fin n) : l i < W := by
    have := (e i).1.isLt
    unfold l
    omega
  have hv' (k : Fin W) (j : Row86 K) : v k j < 2*W*V := by
    apply (hhi k j).trans_le
    rw [show 2*W*V = 2*V*W by ring]
    exact Nat.mul_le_mul_left _ k.isLt
  have hentry (i j : Fin n) :
      ((2:ℝ)^r (e j).1 (e j).2 * 3^s (e j).1 (e j).2 * (p:ℝ)^u j)^l i=exp (a i j+δ i j) ∧
      |b i j| ≤ exp J ∧ (0≤a i j ∧ a i j≤0.07*J) ∧ |δ i j|≤exp (-3*J) := by
    have hr' := hr (e j).1 (e j).2
    have hs' := hs (e j).1 (e j).2
    have hvg := hv' (e j).1 (e j).2
    exact invEntry89 H hh hk hv hw (J:=J) rfl P.iupper hr' hs' hvg (hl i) (e i).2.lt
      (P.xy _ _ _ hr' hs' hvg)
  have hn' : 2*n=4*h^2*K*(K+1) := by rw [← hw]; exact hn
  obtain ⟨U, hdim, hrow⟩ := planeRank85 P.hmin (J:=J) rfl hn' x y
  have hp3 : 3 < p := by
    have hm := Real.log_le_self (Nat.cast_nonneg (α:=ℝ) p)
    exact_mod_cast (show (3:ℝ)<p by linarith only [H.hpL,hm])
  refine ⟨n,J,⟨C,b,a,δ,U,hn0,hj,hsize,?_,fun i j => (hentry i j).2.1,
    fun i j => (hentry i j).2.2.1,fun i j => (hentry i j).2.2.2,?_,hdim⟩,
    planeLayers86 H.hp hp3 e _ r s v X Y hlo hhi hB⟩
  · intro i j
    rw [← (hentry i j).1]
    simp only [C,planeC86,powers86,planeB86,Matrix.of_apply,b,x,y,l,u]
    push_cast
    ring
  · intro i
    convert hrow _ _ (l i*log 2/M) (l i*log 3/M) (e i).2.lt using 1
    ext j
    simp only [trunc85, Matrix.of_apply, b, a]
    congr 1
    apply sum_congr rfl
    intro m _
    ring

end

end
section
open Stage86
open Stage85 Real
set_option maxHeartbeats 1800000

/-- The case without a short relation. -/
theorem invLong89 {p d M E T : ℕ} (H : Narrow89 p d M E T)
    (hn : ¬Short86 M E T ⌈log d⌉₊) :
    ∃ (n J : ℕ) (F : Interpolation85 n J), Nonempty (Layers85 p F.C) := by
  let h := ⌈log d⌉₊
  let K := ⌈200000000*(h:ℝ)^5*log p⌉₊
  let I := ⌈(K:ℝ)/(300*h)⌉₊
  let V := 100000*h^2
  let W := 4*h^2
  have P : Params86 p d M E T h K I V W := invParams89 H rfl rfl rfl rfl rfl
  choose r s v hr hs hlo hhi hb using invPick89 H P rfl rfl hn
  exact invBuildPlane89 H rfl rfl rfl rfl P r s v hr hs hlo hhi hb

theorem invForcedShort89 {p d M E T : ℕ} (H : Narrow89 p d M E T) :
    Short86 M E T ⌈log d⌉₊ := by
  by_contra hn
  obtain ⟨_,_,F,⟨G⟩⟩ := invLong89 H hn
  exact incompatible85 H.hp F G

end

end Stage89
