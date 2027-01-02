import Conic119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

open Polynomial

noncomputable def mirror119 {K : Type*} [Field K] (A B D s t : K) : K[X] :=
  let U := par119 (-B) D
  let V := par119 A D
  let L := -(A+B)
  C (L^2)*(C s*V-C t*U)^2 + C (A*L*s)*U*V^2 + C (B*L*t)*V*U^2 + C D*(U^2*V^2)

theorem degMirror119 {K : Type*} [Field K] (A B D s t : K) (hD : D≠0) :
    (mirror119 A B D s t).natDegree = 8 := by
  have hn (a : K) : par119 a D ≠ 0 := by
    intro he
    have := degPar119 a D
    simp [he] at this
  have hd : (C D * ((par119 (-B) D)^2*(par119 A D)^2)).natDegree = 8 := by
    rw [natDegree_C_mul hD, natDegree_mul (pow_ne_zero _ (hn _)) (pow_ne_zero _ (hn _)),
      natDegree_pow, natDegree_pow, degPar119, degPar119]
  unfold mirror119
  dsimp only
  refine (natDegree_add_eq_right_of_natDegree_lt ?_).trans hd
  rw [hd]
  unfold par119
  compute_degree!

theorem mirrorRoot119 {K : Type*} [Field K] {A B D x y w z : K}
    (h : conic119 A B D x y = 0) (hc : conic119 A B D w z = 0) :
    (mirror119 A B D (w*x) (z*y)).eval (x-y) = 0 := by
  obtain ⟨hx,hy⟩ := param119 h
  have h1 : (par119 (-B) D).eval (x-y) = -(A+B)*x := by
    simp only [par119,eval_add,eval_pow,eval_X,eval_mul,eval_C,neg_mul,←sub_eq_add_neg]
    simpa only [neg_mul] using hx
  have h2 : (par119 A D).eval (x-y) = -(A+B)*y := by
    simp only [par119,eval_add,eval_pow,eval_X,eval_mul,eval_C]
    exact hy
  simp only [mirror119,eval_add,eval_pow,eval_sub,eval_mul,eval_C,h1,h2]
  unfold conic119 at hc
  linear_combination (A+B)^4*x^2*y^2*hc

/-- At most eight possible differences for two fixed complex absolute values.
If A+B is nonzero, the difference determines both coordinates by param119. -/
theorem mirror119_bound {A B D : ℂ} (ha : star A = A) (hb : star B = B) (hd : star D = D)
    (hD : D≠0) (s t : ℝ) :
    ∃ T : Finset ℂ, T.card ≤ 8 ∧ ∀ x y : ℂ, conic119 A B D x y = 0 →
      ‖x‖ = s → ‖y‖ = t → x-y ∈ T := by
  obtain ⟨T,ht,hr⟩ := rootCount119 (degMirror119 A B D ((s:ℂ)^2) ((t:ℂ)^2) hD) (by decide)
  refine ⟨T,ht,fun x y h hs hty => hr (x-y) ?_⟩
  have hc : conic119 A B D (star x) (star y) = 0 := by
    have H := congrArg star h
    simp only [conic119, star_add,star_sub,star_pow,star_mul,star_zero,ha,hb,hd] at *
    simpa only [mul_comm] using H
  rw [←hs,←hty,←Complex.conj_mul',←Complex.conj_mul']
  exact mirrorRoot119 h hc

end Stage119
