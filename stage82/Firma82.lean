import Cota20
import NormalB21
import Minor82

namespace Stage82
open Cubic850
open Real

variable {B : ℤ} {q t u W K H J : ℕ}

private theorem separaB82 (hB : B ≠ 0) (ha : |(B:ℝ)| = (q:ℝ))
    (e : Fin (W*K) ≃ Fin W × Fin K) (l m : Fin (W*K) → ℕ)
    (σ : Equiv.Perm (Fin (W*K))) :
    ∑ j, ((e (σ j)).1.val : ℝ) * log |(B:ℝ)⁻¹^(l j)*(-2:ℝ)^(m j)| =
      (dot20 e m σ : ℝ)*log 2 - (dot20 e l σ : ℝ)*log q := by
  have hx : (B:ℝ)⁻¹ ≠ 0 := inv_ne_zero (Int.cast_ne_zero.mpr hB)
  unfold dot20
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [log_abs, log_mul (pow_ne_zero _ hx) (pow_ne_zero _ (by norm_num)), log_pow, log_pow,
    log_inv, ← log_abs (B:ℝ), ha, log_neg_eq_log, Nat.cast_mul,
    Nat.cast_mul]
  ring

theorem cotaRealB82 (a : ℕ) (hlo : 0.479*log q ≤ a*log 2)
    (hhi : (a:ℝ)*log 2 ≤ 0.521*log q) (hq : 0 < q) (hB : B ≠ 0) (ha : |(B:ℝ)| = (q:ℝ))
    (hW : 0 < W) (hK : 0 < K) (hH : 0 < H) (hJ : 0 < J)
    (e : Fin (W*K) ≃ Fin W × Fin K) (l m : Fin (W*K) → ℕ)
    (hl : ∀ j, l j < H) (hm : ∀ j, m j < J)
    (hi : Function.Injective (fun j => (l j,m j)))
    (τ υ : Equiv.Perm (Fin (W*K))) (F : ℝ) (hF : 1 ≤ F)
    (hn : ∀ j, ((t*l j+u*shift82 a l m j : ℕ) : ℝ) ≤ 4*K*F) (hd : (matBR21 B t u e l (shift82 a l m)).det ≠ 0)
    :
    log (|(matBR21 B t u e l (shift82 a l m)).det| * (q:ℝ)^(dot20 e l τ) / 2^(dot20 e (shift82 a l m) υ)) ≤
      radio82 W K H J (log q) (log 2) + (W:ℝ)*K^2/2*(log F+3/2) +
      (W:ℝ)*K*log (2*W*K : ℝ) := by
  let R := radio82 W K H J (log q) (log 2) - (dot20 e l τ : ℝ)*log q +
    (dot20 e (shift82 a l m) υ : ℝ)*log 2
  let x := fun j => (B:ℝ)⁻¹^(l j)*(-2:ℝ)^(shift82 a l m j)
  have hx (j) : x j ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (inv_ne_zero (Int.cast_ne_zero.mpr hB))) (pow_ne_zero _ (by norm_num))
  have hr (σ : Equiv.Perm (Fin (W*K))) :
      ∑ j, ((e (σ j)).1.val : ℝ) * log |x j| ≤ R := by
    unfold x R
    rw [separaB82 hB ha]
    have hC := cauchy82 hW hK hH hJ e l m hl hm hi σ τ υ (log q) (log 2)
      (log_nonneg (by exact_mod_cast hq)) (log_nonneg (by norm_num)) a hlo hhi
    linarith only [hC]
  have h := cota20 hW hK (fun j => t*l j+u*shift82 a l m j) x e F R hF
    (fun j => by rw [← mul_assoc]; exact hn j) hx hr hd
  have hd' := (abs_pos.mpr hd).ne'
  rw [log_div (mul_ne_zero hd' (by positivity)) (by positivity),
    log_mul hd' (by positivity), log_pow, log_pow]
  unfold matBR21
  unfold x R at h
  linarith only [h]

/-- Both signs of the base prime to 3 give a nonzero integer determinant.
The extracted factor preserves the full ternary divisibility on D. -/
theorem firma82 (a : ℕ) (hlo : 0.479*log q ≤ a*log 2)
    (hhi : (a:ℝ)*log 2 ≤ 0.521*log q) (hq : 0 < q) (hb : B=(q:ℤ) ∨ B = -(q:ℤ)) (ho : ¬ (3:ℤ) ∣ B)
    (hc : Nat.Coprime t u) (hh : H ≤ u ∨ gridHeight W K H ≤ t)
    (hH : 0 < H) (hw : 0 < W) (hk : 0 < K) (hj : 0 < gridHeight W K H)
    (e : Fin (W*K) ≃ Fin W × Fin K) (F : ℝ) (hF : 1 ≤ F)
    (hn : ∀ l m : ℕ, l < H → m < gridHeight W K H → ((t*l+u*(m+a*l):ℕ):ℝ) ≤ 4*K*F) :
    ∃ (l m : Fin (W*K) → ℕ) (Z D : ℤ),
      (¬ (3:ℤ) ∣ Z) ∧ D ≠ 0 ∧ (matB21 B t u e l m).det = Z*D ∧
      log |(D:ℝ)| ≤ radio82 W K H (gridHeight W K H) (log q) (log 2) +
        (W:ℝ)*K^2/2*(log F+3/2) + (W:ℝ)*K*log (2*W*K : ℝ) := by
  have ha : |(B:ℝ)| = (q:ℝ) := by
    rcases hb with rfl | rfl <;> simp
  have hB : B ≠ 0 := by
    intro h
    simp [h] at ha
    exact (show (q:ℝ) ≠ 0 by positivity) ha.symm
  obtain ⟨l,m,hl,hm,hi,hd⟩ := minor82 a hB hc hh hH hw hk e
  obtain ⟨τ,υ,D,_,_,hD,he,he'⟩ := normalB21 hB hd
  refine ⟨l,shift82 a l m,_,D,?_,hD,he,?_⟩
  · exact Int.prime_three.not_dvd_mul
      (fun h => ho (Int.prime_three.dvd_of_dvd_pow h))
      (fun h => (show ¬ (3:ℤ) ∣ -2 by norm_num) (Int.prime_three.dvd_of_dvd_pow h))
  · have hd' : (matBR21 B t u e l (shift82 a l m)).det ≠ 0 := by
      have h := (Int.cast_ne_zero (α := ℝ)).mpr hd
      rw [escalaB21 ℝ hB] at h
      exact right_ne_zero_of_mul h
    rw [he',ha]
    exact cotaRealB82 a hlo hhi hq hB ha hw hk hH hj e l m hl hm hi τ υ F hF
      (fun j => hn _ _ (hl j) (hm j)) hd'

end Stage82
#print axioms Stage82.firma82
