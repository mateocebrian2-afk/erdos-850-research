import Coeff38
/-!
Cota arquimediana para los dos polinomios de Padé cúbicos.
La recurrencia de Jacobi se prueba coeficiente a coeficiente.
-/
namespace Stage87
open Cubic850.N38 Polynomial Finset
noncomputable section
set_option maxHeartbeats 1500000

private def W (e : ℚ) (j : ℕ) := (3 : ℚ)^j * j.factorial * block 3 e j
private def J (e : ℚ) (n : ℕ) : ℚ[X] :=
  ∑ j ∈ range (n+1), C (block 3 e n * block 3 (-e) n /
                        (W (-e) j * W e (n-j))) * X^j

private theorem wpos (e : ℚ) (he : -1 ≤ e) (j : ℕ) : 0 < W e j := by
  have H := blockPos (m:=3) (n:=j) (by decide) he
  unfold W
  positivity

private theorem J_eq (e : ℚ) (he : -1 ≤ e) (he' : e ≤ 1) (n : ℕ) :
    J e n = ∑ j ∈ range (n+1), C (tailBlock 3 e n j * tailBlock 3 (-e) n (n-j) /
                                  scale 3 n j) * X^j := by
  apply sum_congr rfl
  intro j hj
  have hj : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have H := tailBlockCombine 3 (-e) (show n-j≤n by omega)
  rw [show n-(n-j)=j by omega] at H
  rw [←tailBlockCombine 3 e hj, ←H]
  have hw : block 3 e (n-j) ≠ 0 := (blockPos (by decide) he).ne'
  have hv : block 3 (-e) j ≠ 0 := (blockPos (by decide) (by linarith)).ne'
  congr 2
  unfold scale W
  push_cast
  rw [show (3:ℚ)^n = 3^j*3^(n-j) by rw [←pow_add,Nat.add_sub_of_le hj]]
  field_simp

private theorem Jcoeff (e : ℚ) (n j : ℕ) : (J e n).coeff j =
    if j ≤ n then block 3 e n * block 3 (-e) n / (W (-e) j * W e (n-j)) else 0 := by
  simp [J,finset_sum_coeff,Nat.lt_succ_iff]

private theorem block_s (e : ℚ) (n : ℕ) : block 3 e (n+1) =
    block 3 e n * (3*((n:ℚ)+1)+e) := by
  simp [block,prod_range_succ]

private theorem W_s (e : ℚ) (n : ℕ) : W e (n+1) =
    W e n * (3*((n:ℚ)+1)) * (3*((n:ℚ)+1)+e) := by
  simp only [W,block_s,pow_succ,Nat.factorial_succ]
  push_cast
  ring

private def D (e x : ℚ) := 9*x^2-e^2
private def F (e x : ℚ) := (3*x)*(3*x+e)

private theorem cdown (e : ℚ) (he : -1 ≤ e) (he' : e ≤ 1) (n j : ℕ) :
    D e (n+1) * (J e n).coeff j =
    F e (n+1-j) * (J e (n+1)).coeff j := by
  rw [Jcoeff,Jcoeff]
  by_cases hj : j ≤ n
  · rw [if_pos hj, if_pos (by omega), show n+1-j=n-j+1 by omega, W_s, block_s, block_s]
    have h1 := wpos e he (n-j)
    have h2 := wpos (-e) (by linarith) j
    have h3 : 0 < 3*(((n-j:ℕ):ℚ)+1)+e := by
      have : 0 ≤ ((n-j:ℕ):ℚ) := by positivity
      linarith
    have h4 : 0 < ((n-j:ℕ):ℚ)+1 := by positivity
    unfold F D
    rw [show (n:ℚ)+1-j=((n-j:ℕ):ℚ)+1 by rw [Nat.cast_sub hj];ring]
    field_simp
    ring
  · rw [if_neg hj]
    split_ifs with h
    · have hje : j=n+1 := by omega
      subst j
      simp [F]
    · ring

private theorem cshift (e : ℚ) (he : -1 ≤ e) (he' : e ≤ 1) (n j : ℕ) :
    D e (n+1) * (X * J e n).coeff j =
    F (-e) j * (J e (n+1)).coeff j := by
  cases j with
  | zero => simp [F]
  | succ j =>
    rw [coeff_X_mul,Jcoeff,Jcoeff]
    by_cases hj : j ≤ n
    · rw [if_pos hj, if_pos (by omega), Nat.succ_sub_succ_eq_sub, W_s, block_s, block_s]
      have h1 := wpos e he (n-j)
      have h2 := wpos (-e) (by linarith) j
      have h3 : 0 < 3*((j:ℚ)+1)+ -e := by
        have : 0 ≤ (j:ℚ) := by positivity
        linarith
      unfold F D
      push_cast
      field_simp
      ring
    · rw [if_neg hj, if_neg (by omega)]
      ring


private theorem cshift2 (e : ℚ) (he : -1 ≤ e) (he' : e ≤ 1) (n j : ℕ) :
    D e (n+1) * (X * (X * J e n)).coeff j =
    F (-e) (j-1) * (X * J e (n+1)).coeff j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul, coeff_X_mul (J e (n+1)), Nat.cast_succ, add_sub_cancel_right]
    exact cshift e he he' n j

private theorem combine (t j e a b c d f g : ℚ) (ht : 1 ≤ t) (he : -1 ≤ e) (he' : e ≤ 1)
    (hb : D e (t+1) * b = F e (t+1-j) * a)
    (hc : D e (t+1) * c = F (-e) j * a)
    (hd : D e t * d = F e (t-j) * b)
    (hf : D e t * f = F (-e) j * b)
    (hg : D e t * g = F (-e) (j-1) * c) :
    9*t*(t+1)*a - 9*t*(2*t+1)*(b+c) + D e t*(d-2*f+g) = 0 := by
  have hn : D e (t+1) ≠ 0 := by
    unfold D
    nlinarith
  apply mul_left_cancel₀ hn
  unfold D F at *
  linear_combination
    (9*(t+1)^2-e^2)*(hd - 2*hf + hg)
    + (-9*t*(2*t+1)+3*(t-j)*(3*(t-j)+e)-2*3*j*(3*j-e))*hb
    + (-9*t*(2*t+1)+3*(j-1)*(3*(j-1)-e))*hc

private theorem Jrec (e : ℚ) (he : -1 ≤ e) (he' : e ≤ 1) (n : ℕ) :
    let t := (n:ℚ)+1
    C (9*t*(t+1))*J e (n+2) - C (9*t*(2*t+1))*(J e (n+1)+X*J e (n+1)) +
      C (D e t)*(J e n-C 2*(X*J e n)+X*(X*J e n)) = 0 := by
  dsimp only
  ext j
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_zero]
  have hb := cdown e he he' (n+1) j
  have hc := cshift e he he' (n+1) j
  rw [Nat.cast_succ] at hb hc
  exact combine _ _ _ _ _ _ _ _ _ (by simp) he he' hb hc
    (cdown e he he' n j) (cshift e he he' n j) (cshift2 e he he' n j)

private def P (e : ℚ) (n : ℕ) := (125/128:ℚ)^n * (J e n).eval (-3/125)

private theorem Prec (e : ℚ) (he : -1 ≤ e) (he' : e ≤ 1) (he2 : e^2 = 1) (n : ℕ) :
    let t := (n:ℚ)+1
    9*t*(t+1)*P e (n+2) - 9*t*(2*t+1)*(61/64)*P e (n+1) +
      (9*t^2-1)*P e n = 0 := by
  have H := congrArg (Polynomial.eval (-3/125)) (Jrec e he he' n)
  simp only [eval_add,eval_sub,eval_C,eval_mul,eval_X,eval_zero,D,he2] at H
  dsimp only [P]
  rw [pow_succ,pow_succ]
  linear_combination (125/128)^n * (125/128)^2 * H


/-- Forma cuadrática definida positiva asociada al argumento x = 61/64. -/
private def E (u v : ℚ) := u^2 + v^2 - 2*(61/64)*u*v

private theorem Eb (u v : ℚ) : u^2 ≤ 16*E u v := by
  unfold E
  nlinarith [sq_nonneg (64*v-61*u),sq_nonneg u]

private theorem Estep (t w u v : ℚ) (ht : 1 ≤ t)
    (h : 9*t*(t+1)*w - 9*t*(2*t+1)*(61/64)*u + (9*t^2-1)*v = 0) :
    t*(t+2)*E w u ≤ (t+1)^2*E u v := by
  have ht0 : 0 < t := by linarith
  have hev : v^2 ≤ 16*E u v := by
    rw [show E u v = E v u by unfold E; ring]
    exact Eb v u
  have he : 0 ≤ E u v := by nlinarith
  have hsq : (9*t*(t+1)*(w-(61/64)*u))^2 = (t*(9*t*((61/64)*u-v))+v)^2 := by
    congr 1
    linear_combination h
  have h1 : 81*t^2*(t+1)*E w u ≤ 81*t^2*(t+1)*E u v + v^2 := by
    apply le_of_mul_le_mul_left _ (show 0<t+1 by positivity)
    have h2 := mul_nonneg ht0.le (sq_nonneg (9*t*((61/64)*u-v)-v))
    have h3 := mul_nonneg (show 0 ≤ t+1 by positivity)
      (sq_nonneg (9*t*((61/64)*u-v)))
    unfold E
    linear_combination hsq + h2 + h3
  apply le_of_mul_le_mul_left _ (show 0 < 81*t*(t+1) by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t+2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hev (show 0 ≤ t+2 by positivity)
  have h4 := mul_nonneg (show 0 ≤ 81*t*(t+1)-16*(t+2) by nlinarith) he
  linear_combination h2 + h3 + h4

private theorem Pzero (e : ℚ) : P e 0 = 1 := by
  simp [P,J,W,block]

private theorem Pone (e : ℚ) (he : -1 ≤ e) (he' : e ≤ 1) :
    P e 1 = 61/64-e/3 := by
  rw [P,J_eq e he he']
  norm_num [Finset.sum_range_succ,tailBlock,scale]
  ring

private theorem boundE (e : ℚ) (he : -1 ≤ e) (he' : e ≤ 1) (he2 : e^2 = 1) (n : ℕ) :
    2*((n:ℚ)+2)*E (P e (n+1)) (P e n) ≤ n+1 := by
  induction n with
  | zero =>
    rw [Pzero,Pone e he he']
    unfold E
    push_cast
    nlinarith
  | succ n ih =>
    have H := Estep _ _ _ _ (by simp) (Prec e he he' he2 n)
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℚ)+1 by positivity)
    linear_combination 2*H + ((n:ℚ)+2)*ih

private theorem boundP (e : ℚ) (he : -1 ≤ e) (he' : e ≤ 1) (he2 : e^2 = 1) (n : ℕ) :
    |(125:ℚ)^n * (J e n).eval (-3/125)| ≤ 3 * 128^n := by
  have h : |P e n| ≤ 3 := by
    cases n with
    | zero => norm_num [Pzero]
    | succ n =>
      have h := boundE e he he' he2 n
      have h2 : E (P e (n+1)) (P e n) ≤ 1/2 := by
        apply le_of_mul_le_mul_left _ (show 0 < 2*((n:ℚ)+2) by positivity)
        linarith
      have h3 := Eb (P e (n+1)) (P e n)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [P,div_pow,div_mul_eq_mul_div,abs_div,abs_of_pos (show (0:ℚ)<128^n by positivity)] at h
  exact (div_le_iff₀ (by positivity)).mp h

theorem heightA87 (n : ℕ) :
    |(125:ℚ)^n * (padeA 3 n).eval (-3/125)| ≤ 3 * 128^n := by
  have h := boundP 1 (by norm_num) (by norm_num) (by norm_num) n
  rw [J_eq _ (by norm_num) (by norm_num)] at h
  exact h

theorem heightB87 (n : ℕ) :
    |(125:ℚ)^n * (padeB 3 n).eval (-3/125)| ≤ 3 * 128^n := by
  have h := boundP (-1) (by norm_num) (by norm_num) (by norm_num) n
  rw [J_eq _ (by norm_num) (by norm_num), neg_neg] at h
  exact h

end
end Stage87

