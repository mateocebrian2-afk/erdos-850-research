import Plane86
import Span85
import Size86
import Entry86

namespace Stage86
open Stage85 Matrix Finset Real
noncomputable section
set_option maxHeartbeats 2600000
variable {W K p d M E T h I V : ℕ}

/-- A certificate for the bivariate construction once a good binomial
    evaluation minor has been selected in each block. -/
theorem buildPlane86 (H : Narrow85 p d M E T) (hh : h=⌈log d⌉₊)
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
    exact entry86 H hh hk hv hw (J:=J) rfl P.iupper hr' hs' hvg (hl i) (e i).2.lt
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
end Stage86
#print axioms Stage86.buildPlane86
