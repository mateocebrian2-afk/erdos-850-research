import Datos32

namespace Cubic850.N32
open Finset Matrix Real N30 Momentos26
set_option maxHeartbeats 1500000

noncomputable def Uraw (n : ℕ) (l : Id7 n → Fin 4) (m : Id7 n → ℕ) (j : Id7 n) : ℝ :=
  (100*n:ℝ)*(21636/100000-envr (l j) (((m j:ℝ)-(heights n (l j)-1)/2)/(100*n:ℝ)))

noncomputable def sraw (n : ℕ) (k : Fin 7) : ℝ := (100*n:ℝ)*(sq k:ℝ)
noncomputable def lraw (n : ℕ) (k : Fin 7) (v : Fin 3) : ℝ := (100*n:ℝ)*(lq k v:ℝ)

theorem Uraw_le {n : ℕ} (hn : 334 ≤ n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (k : Fin 7) (j : Id7 n) :
    Uraw n l m j ≤ (k.val:ℝ)*(shifts n (l j)+m j)+sraw n k+
       lraw n k (N29.residue3 (fun j => (l j).val) j) := by
  let z := ((m j:ℝ)-(heights n (l j)-1)/2)/(100*n:ℝ)
  have he := envr_ge (l j) k z
  have H := mul_le_mul_of_nonneg_left he (show 0 ≤ (100*n:ℝ) by positivity)
  have Hc := centerIdentity hn (l j) (m j)
  change _ = (100*n:ℝ)*((cq (l j):ℝ)+z)+5/2 at Hc
  have hr : r3 (l j) = N29.residue3 (fun j => (l j).val) j := rfl
  rw [←hr]
  have hk := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k.val) (show (0:ℝ)≤5/2 by norm_num)
  unfold Uraw sraw lraw fr at *
  change (100*n:ℝ)*(21636/100000-envr (l j) z) ≤ _
  nlinarith only [H, congrArg (fun x : ℝ => (k.val:ℝ)*x) Hc,hk]

theorem sumUraw {n : ℕ} (hn : 334 ≤ n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) :
    -13.11801*(100*n:ℝ)^2 ≤ ∑ j,Uraw n l m j := by
  let K : ℝ := 100*n
  have hK : 0 < K := by dsimp [K];positivity
  have H := envr_sum hn l m hm hi
  change _ / K ≤ _ at H
  have H' := (div_le_iff₀ hK).mp H
  have H'' := mul_le_mul_of_nonneg_left H' hK.le
  unfold Uraw
  change _ ≤ ∑ j,K*(21636/100000-envr (l j) _)
  rw [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  dsimp [K] at H'' ⊢
  nlinarith only [H'']

theorem offsetExact (n : ℕ) : ∑ k,(sizes n k:ℝ)*sraw n k =
    -34.3391652*(100*n:ℝ)^2 := by
  norm_num [Fin.sum_univ_succ,sizes,sraw,sq]
  ring

theorem penaltyExact (n : ℕ) : (∑ k,∑ v,(lraw n k v)^2/(2*(1+N29.geom 3 8))) ≤
    2.412292*(100*n:ℝ)^2 := by
  have H : (∑ k : Fin 7,∑ v : Fin 3, (lq k v:ℝ)^2/(2*(1+N29.geom 3 8))) ≤ 2.412292 := by
    norm_num [Fin.sum_univ_succ,lq,N29.geom,Finset.sum_range_succ]
  have h := mul_le_mul_of_nonneg_left H (sq_nonneg (100*n:ℝ))
  rw [mul_sum] at h
  simp_rw [mul_sum] at h
  simp only [lraw,mul_pow,mul_div_assoc]
  simp only [mul_pow] at h
  exact h.trans_eq (mul_comm _ _)

theorem coeffBound : (1+N29.geom 3 8+2*(8:ℕ):ℝ)/2 ≤ 8.75 := by
  norm_num [N29.geom,Finset.sum_range_succ]

/-- A certified lower coefficient for the coupled three-adic dual,
with the transport normalization left symbolic, not approximated. -/
theorem coupledCoefficient {n : ℕ} (hn : 334 ≤ n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) :
    16.5257*(100*n:ℝ)^2 ≤
      (∑ j,Uraw n l m j)-(∑ k,(sizes n k:ℝ)*sraw n k)-
      (∑ k,∑ v,(lraw n k v)^2/(2*(1+N29.geom 3 8)))-
      (1+N29.geom 3 8+2*(8:ℕ))*(700*n:ℝ)/2-
      ((∑ k,(sizes n k:ℝ)^2)-(700*n:ℝ))/4-1 := by
  have H := sumUraw hn l m hm hi
  have Ho := offsetExact n
  have Hp := penaltyExact n
  have Hc := mul_le_mul_of_nonneg_right coeffBound (show 0 ≤ (700*n:ℝ) by positivity)
  have Hs := sizesSq n
  have hn' : 334 ≤ (n:ℝ) := by exact_mod_cast hn
  have Hn := mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n:ℝ) by positivity)
  norm_num at Hc ⊢
  nlinarith only [H,Ho,Hp,Hc,Hs,Hn,hn']

end Cubic850.N32
#print axioms Cubic850.N32.coupledCoefficient
