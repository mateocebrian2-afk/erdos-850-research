import Entero20
import Radio20

/-!
# Real estimate for the weighted determinant exponents

The centered moment identities through block follow Cauchy20.
Center each coordinate on its full interval. In the mixed term, a single
Cauchy–Schwarz estimate retains the orthogonality of the two coordinates
on the complete rectangle. Restriction to an injectively indexed subset
can only decrease the sum of squares.
-/

namespace Stage82
open Cubic850
open Real Finset

namespace Cauchy82

variable {W K H J : ℕ}

noncomputable def x (N i : ℕ) : ℝ := (i:ℝ) - ((N:ℝ)-1)/2

private theorem first (N : ℕ) :
    ∑ i ∈ range N, (i:ℝ) = (N:ℝ)*((N:ℝ)-1)/2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; push_cast; ring

private theorem second (N : ℕ) :
    ∑ i ∈ range N, (i:ℝ)^2 = (N:ℝ)*((N:ℝ)-1)*(2*(N:ℝ)-1)/6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; push_cast; ring

private theorem center (N : ℕ) : ∑ i : Fin N, x N i.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (x N)]
  unfold x
  rw [sum_sub_distrib,first,sum_const,card_range,nsmul_eq_mul]
  ring

private theorem square (N : ℕ) :
    ∑ i : Fin N, (x N i.val)^2 = (N:ℝ)*((N:ℝ)^2-1)/12 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (x N i)^2)]
  unfold x
  simp only [sub_sq, mul_assoc]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    second,←mul_sum,←sum_mul,first]
  ring

private theorem line (N : ℕ) (A B : ℝ) :
    ∑ i : Fin N, (A+B*x N i.val)^2 =
      (N:ℝ)*A^2 + B^2*((N:ℝ)*((N:ℝ)^2-1)/12) := by
  simp only [add_sq,mul_pow]
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_sum,←mul_sum,center,←mul_sum,square]
  ring

private theorem rectangle (H J : ℕ) (A B : ℝ) :
    ∑ ij : Fin H × Fin J, (A*x H ij.1.val + B*x J ij.2.val)^2 =
      (H:ℝ)*J*(((H:ℝ)^2-1)*A^2+((J:ℝ)^2-1)*B^2)/12 := by
  rw [Fintype.sum_prod_type]
  simp only [line, mul_pow]
  rw [sum_add_distrib,←mul_sum,←mul_sum,square,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem restrict (l m : Fin (W*K) → ℕ)
    (hl : ∀ j, l j < H) (hm : ∀ j, m j < J)
    (hi : Function.Injective (fun j => (l j,m j))) (A B : ℝ) :
    ∑ j, (A*x H (l j) + B*x J (m j))^2 ≤
      (H:ℝ)*J*(((H:ℝ)^2-1)*A^2+((J:ℝ)^2-1)*B^2)/12 := by
  let f : Fin (W*K) → Fin H × Fin J := fun j => (⟨l j,hl j⟩,⟨m j,hm j⟩)
  have hf : Function.Injective f := by
    intro i j h
    exact hi (congrArg (fun ij : Fin H × Fin J => (ij.1.val,ij.2.val)) h)
  let g : Fin H × Fin J → ℝ := fun ij => (A*x H ij.1.val+B*x J ij.2.val)^2
  rw [←rectangle]
  change ∑ j, g (f j) ≤ ∑ ij, g ij
  rw [←sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

noncomputable def z (e : Fin (W*K) ≃ Fin W × Fin K)
    (σ : Equiv.Perm (Fin (W*K))) (j : Fin (W*K)) : ℝ :=
  x W (e (σ j)).1.val

private theorem zsum (e : Fin (W*K) ≃ Fin W × Fin K)
    (σ : Equiv.Perm (Fin (W*K))) :
    ∑ j, z e σ j = 0 := by
  refine Eq.trans ((σ.trans e).sum_comp (fun ij => x W ij.1.val) ) ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_sum,center,mul_zero]

private theorem zsquare (e : Fin (W*K) ≃ Fin W × Fin K)
    (σ : Equiv.Perm (Fin (W*K))) :
    ∑ j, (z e σ j)^2 = (W:ℝ)*((W:ℝ)^2-1)*K/12 := by
  refine Eq.trans ((σ.trans e).sum_comp (fun ij => (x W ij.1.val)^2) ) ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_sum,square]
  ring

private theorem dot (e : Fin (W*K) ≃ Fin W × Fin K) (l : Fin (W*K) → ℕ)
    (σ : Equiv.Perm (Fin (W*K))) (N : ℕ) :
    ∑ j, z e σ j * x N (l j) =
      (dot20 e l σ:ℝ) - ((W:ℝ)-1)/2 * ∑ j, (l j:ℝ) := by
  simp only [x,mul_sub,sum_sub_distrib,←sum_mul,zsum,zero_mul,sub_zero]
  unfold z x dot20
  push_cast
  simp only [sub_mul,sum_sub_distrib,←mul_sum]

private theorem roots {P R T : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R) :
    √(P/12) * √(R*T/12) = √(P*R)/12 * √T := by
  rw [←Real.sqrt_mul (by positivity : 0 ≤ P/12),
    show P/12 * (R*T/12) = ((P*R)/12^2)*T by ring,
    Real.sqrt_mul (by positivity : 0 ≤ P*R/12^2),Real.sqrt_div (by positivity),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 12)]

private theorem block (hW : 0 < W)
    (e : Fin (W*K) ≃ Fin W × Fin K) (l m : Fin (W*K) → ℕ)
    (hl : ∀ j, l j < H) (hm : ∀ j, m j < J)
    (hi : Function.Injective (fun j => (l j,m j)))
    (σ : Equiv.Perm (Fin (W*K))) (A B : ℝ) :
    ∑ j, z e σ j * (A*x H (l j)+B*x J (m j)) ≤
      √((W:ℝ)*((W:ℝ)^2-1)*K*H*J)/12 * √(((H:ℝ)^2-1)*A^2+((J:ℝ)^2-1)*B^2) := by
  have hw : (1:ℝ) ≤ W := by exact_mod_cast hW
  have hw2 : 0 ≤ (W:ℝ)^2-1 := by nlinarith
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ (z e σ)
    (fun j => A*x H (l j)+B*x J (m j))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (restrict l m hl hm hi A B))
    (Real.sqrt_nonneg _)).trans ?_
  rw [zsquare,roots (by positivity) (by positivity),←mul_assoc _ (H:ℝ) (J:ℝ)]

end Cauchy82
open Cauchy82

def shift82 (a : ℕ) (l m : Fin (W*K) → ℕ) : Fin (W*K) → ℕ :=
  fun i => m i + a*l i

theorem dotShift82 (a : ℕ) (e : Fin (W*K) ≃ Fin W × Fin K) (l m : Fin (W*K) → ℕ)
    (σ : Equiv.Perm (Fin (W*K))) :
    dot20 e (shift82 a l m) σ = dot20 e m σ + a*dot20 e l σ := by
  unfold dot20 shift82
  rw [mul_sum, ←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

noncomputable def radio82 (W K H J : ℕ) (L M : ℝ) : ℝ :=
  √((W:ℝ)*((W:ℝ)^2-1)*K*H*J)/12 *
    (√(((H:ℝ)^2-1)*L^2)+2*√(((H:ℝ)^2-1)*(0.521*L)^2+((J:ℝ)^2-1)*M^2))

set_option maxHeartbeats 2400000
set_option linter.unusedVariables false in
theorem cauchy82 {W K H J : ℕ} (hW : 0 < W) (hK : 0 < K) (hH : 0 < H) (hJ : 0 < J)
    (e : Fin (W*K) ≃ Fin W × Fin K) (l m : Fin (W*K) → ℕ)
    (hl : ∀ j, l j < H) (hm : ∀ j, m j < J)
    (hi : Function.Injective (fun j => (l j,m j)))
    (σ τ υ : Equiv.Perm (Fin (W*K))) (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (a : ℕ) (hlo : 0.479*L ≤ a*M) (hhi : (a:ℝ)*M ≤ 0.521*L) :
    ((dot20 e l τ:ℝ) - dot20 e l σ)*L + ((dot20 e (shift82 a l m) σ:ℝ) - dot20 e (shift82 a l m) υ)*M ≤
      radio82 W K H J L M := by
  have b (π : Equiv.Perm (Fin (W*K))) (A B : ℝ) :
      A*((dot20 e l π:ℝ)-((W:ℝ)-1)/2 * ∑ j, (l j:ℝ)) +
        B*((dot20 e m π:ℝ)-((W:ℝ)-1)/2 * ∑ j, (m j:ℝ)) ≤
        √((W:ℝ)*((W:ℝ)^2-1)*K*H*J)/12 * √(((H:ℝ)^2-1)*A^2+((J:ℝ)^2-1)*B^2) := by
    rw [←dot e l π H,←dot e m π J,mul_sum,mul_sum,←sum_add_distrib]
    refine le_trans (le_of_eq ?_) (block hW e l m hl hm hi π A B)
    apply sum_congr rfl
    intro i _
    ring

  have h := add_le_add (add_le_add (b τ L 0) (b υ (-(a:ℝ)*M) (-M))) (b σ (a*M-L) M)
  simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,neg_sq] at h
  have hh : 0≤(H:ℝ)^2-1 := by
    have hh' : 1≤(H:ℝ) := by exact_mod_cast (show 1≤H by omega)
    nlinarith
  let G := √((W:ℝ)*((W:ℝ)^2-1)*K*H*J)/12
  have hg : 0≤G := by unfold G; positivity
  have aux (y : ℝ) (hy : |y|≤0.521*L) :
      G*√(((H:ℝ)^2-1)*y^2+((J:ℝ)^2-1)*M^2) ≤
      G*√(((H:ℝ)^2-1)*(0.521*L)^2+((J:ℝ)^2-1)*M^2) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hsq
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add_right
      (mul_le_mul_of_nonneg_left hsq hh) _)) hg
  have h1 := aux (-(a:ℝ)*M) (abs_le.mpr (by constructor <;> linarith))
  have h2 := aux (a*M-L) (abs_le.mpr (by constructor <;> linarith))
  rw [dotShift82,dotShift82]
  push_cast
  unfold G at h1 h2
  unfold radio82
  linarith only [h,h1,h2]
end Stage82
#print axioms Stage82.cauchy82
