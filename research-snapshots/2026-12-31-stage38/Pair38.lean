import Det38
namespace Cubic850.N38
open Polynomial
noncomputable section

theorem normalizedEval (F : ℤ[X]) (G : ℚ[X]) (s h : ℚ) (D : ℤ)
    (H : F.map (Int.castRingHom ℚ) = C s*G.comp (C h*X)) :
    ((F.eval D:ℤ):ℚ) = s*G.eval (h*D) := by
  have E := congrArg (Polynomial.eval (D:ℚ)) H
  rw [eval_map,show (D:ℚ)=(Int.castRingHom ℚ) D from rfl,eval₂_at_apply] at E
  simpa only [eval_mul,eval_C,eval_comp,eval_X] using E

/-- Two consecutive normalized integer pairs are independent whenever the
    target is different from the anchor power and both scales are nonzero. -/
theorem normalizedDet (A B A' B' : ℤ[X]) {m n : ℕ} (hm : 2≤m)
    (a D : ℤ) (ha : a≠0) (hD : D≠a^m) {s t : ℚ} (hs : s≠0) (ht : t≠0)
    (hA : A.map (Int.castRingHom ℚ) = C s * (padeA m n).comp (C ((a:ℚ)^m)⁻¹*X))
    (hB : B.map (Int.castRingHom ℚ) = C s * (padeB m n).comp (C ((a:ℚ)^m)⁻¹*X))
    (hA' : A'.map (Int.castRingHom ℚ) = C t * (padeA m (n+1)).comp (C ((a:ℚ)^m)⁻¹*X))
    (hB' : B'.map (Int.castRingHom ℚ) = C t * (padeB m (n+1)).comp (C ((a:ℚ)^m)⁻¹*X)) :
    (a*A.eval D)*B'.eval D ≠ (a*A'.eval D)*B.eval D := by
  have a0 : (a:ℚ)≠0 := by exact_mod_cast ha
  have q0 : (a:ℚ)^m≠0 := pow_ne_zero _ a0
  let u : ℚ := ((a:ℚ)^m)⁻¹*D
  have hu : u≠1 := by
    intro h
    have H : ((a:ℚ)^m)⁻¹*(D:ℚ)=1 := h
    have H' := congrArg (fun w : ℚ => (a:ℚ)^m*w) H
    dsimp only at H'
    rw [←mul_assoc,mul_inv_cancel₀ q0,one_mul,mul_one] at H'
    exact hD (by exact_mod_cast H')
  intro hz
  have E : (a:ℚ)*((A.eval D:ℤ):ℚ)*((B'.eval D:ℤ):ℚ) =
      (a:ℚ)*((A'.eval D:ℤ):ℚ)*((B.eval D:ℤ):ℚ) := by exact_mod_cast hz
  rw [normalizedEval A _ _ _ D hA,normalizedEval B _ _ _ D hB,
    normalizedEval A' _ _ _ D hA',normalizedEval B' _ _ _ D hB'] at E
  change (a:ℚ)*(s*(padeA m n).eval u)*(t*(padeB m (n+1)).eval u) =
    (a:ℚ)*(t*(padeA m (n+1)).eval u)*(s*(padeB m n).eval u) at E
  have E' : ((a:ℚ)*s*t)*((padeA m n).eval u*(padeB m (n+1)).eval u) =
    ((a:ℚ)*s*t)*((padeA m (n+1)).eval u*(padeB m n).eval u) := by
    linear_combination E
  exact detEvalNe hm hu (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero a0 hs) ht) E')
end
end Cubic850.N38
#print axioms Cubic850.N38.normalizedDet
