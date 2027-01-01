import Cauchy82
import NormalB21
namespace Stage82
open Cubic850
set_option maxHeartbeats 1300000
theorem minor82 {B : ℤ} {t u W K H : ℕ} (a : ℕ)
    (hB : B ≠ 0) (hc : Nat.Coprime t u) (hh : H ≤ u ∨ gridHeight W K H ≤ t)
    (hH : 0 < H) (hw : 0 < W) (hk : 0 < K) (e : Fin (W*K) ≃ Fin W × Fin K) :
    ∃ l m : Fin (W*K) → ℕ, (∀ j, l j < H) ∧ (∀ j, m j < gridHeight W K H) ∧
    Function.Injective (fun j => (l j,m j)) ∧ (matB21 B t u e l (shift82 a l m)).det ≠ 0 := by
  let V := (B:ℚ)⁻¹*(-2:ℚ)^a
  have hv : V≠0 := by unfold V; simp [hB]
  have hc' := (Nat.coprime_add_mul_left_left t u a).mpr hc
  obtain ⟨l,m,hl,hm,hi,hd⟩ :=
    menor21flex V hv hc' (show H ≤ u ∨ gridHeight W K H ≤ t+u*a by omega) hH hw hk e
  refine ⟨l,m,hl,hm,hi,?_⟩
  apply (Int.cast_ne_zero (α := ℚ)).mp
  rw [escalaB21 ℚ hB]
  apply mul_ne_zero (pow_ne_zero _ (by simp [hB]))
  have hn (i : Fin (W*K)) : t*l i+u*shift82 a l m i=(t+u*a)*l i+u*m i := by
    unfold shift82
    ring
  have hx (i : Fin (W*K)) : (B:ℚ)⁻¹^l i * (-2:ℚ)^shift82 a l m i=V^l i*(-2:ℚ)^m i := by
    unfold V shift82
    rw [mul_pow,pow_add,pow_mul]
    ring
  simpa only [hn,hx] using hd
end Stage82
#print axioms Stage82.minor82
