import Parametros11_28
import Cinco850
import Techo13Completo
namespace Cubic850.Momentos26.Cert11
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
open Real Finset Set N13V Cauchy20

/-- Finite data needed by the complete analytical reduction. -/
def Checks11 : Prop :=
  ∀ i : Fin 40, 0 ≤ A i ∧ 0 ≤ curvatures i 0 ∧ 0 ≤ curvatures i 1 ∧
  (∀ k : Fin 5, 1 ≤ F i/α k ∧ (F i/α k)^1000 ≤ (2:ℚ)^(logpowers i k) ∧
      (∑ d : Fin 10, |slopes i k d| *((d.val+1:ℕ):ℚ)^4*(11/(2*F i))^2) ≤ curvatures i 0 ∧
      (∑ d : Fin 10, |slopes i k d| *((d.val+1:ℕ):ℚ)^4*(1/(2*F i))^2) ≤ curvatures i 1) ∧
  total i ≤ 24.36

def degreeEmb : Fin 10 ↪ ℕ := ⟨fun d => d.val+1, fun a b h => Fin.ext (by change a.val+1=b.val+1 at h;omega)⟩
def degrees : Finset ℕ := univ.map degreeEmb

theorem techo_from_checks (Hcheck : Checks11) : N13V.Techo11 := by
  intro n t q b hk hq hb ht hbudget e l m hl hm hi hd τ υ hmax hmin
  let K : ℝ := 5*n
  let J := gridHeight 5 (5*n) 3
  have hK : 30000 ≤ K := by dsimp [K];exact_mod_cast hk
  have hK0 : 0 < K := by linarith
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hscale : 0 < K^2*log 2 := by positivity
  have hJ : (J:ℝ) ≤ (D:ℝ)*K := by
    have hh : 3000*J ≤ 5001*(5*n) := by dsimp [J,gridHeight];omega
    have hh' : (3000:ℝ)*J ≤ 5001*K := by dsimp [K];exact_mod_cast hh
    norm_num [D]
    linarith
  obtain ⟨i,hiT,hiA⟩ := parameter11 hK0 ht (by norm_num [R,K]; norm_num at hbudget; exact hbudget)
  obtain ⟨hA,hCy,hCt,hPar,hTotal⟩ := Hcheck i
  have hAr : 0 ≤ (A i:ℝ) := by exact_mod_cast hA
  have hCyr : 0 ≤ (curvatures i 0:ℝ) := by exact_mod_cast hCy
  have hCtr : 0 ≤ (curvatures i 1:ℝ) := by exact_mod_cast hCt
  have hpy (k : Fin 5) : (∑ d : Fin 10, |(slopes i k d:ℝ)| *((d.val+1:ℕ):ℝ)^4*
      (11/(2*(F i:ℝ)))^2) ≤ (curvatures i 0:ℝ) := by exact_mod_cast (hPar k).2.2.1
  have hpt (k : Fin 5) : (∑ d : Fin 10, |(slopes i k d:ℝ)| *((d.val+1:ℕ):ℝ)^4*
      (1/(2*(F i:ℝ)))^2) ≤ (curvatures i 1:ℝ) := by exact_mod_cast (hPar k).2.2.2
  have hpf (k : Fin 5) : 1 ≤ (F i:ℝ)/(α k:ℝ) ∧
      ((F i:ℝ)/(α k:ℝ))^1000 ≤ (2:ℝ)^(logpowers i k) :=
    ⟨by exact_mod_cast (hPar k).1,by exact_mod_cast (hPar k).2.1⟩
  have htot : (total i:ℝ) ≤ 24.36 := by
    have H : (total i:ℝ) ≤ ((24.36:ℚ):ℝ) := by exact_mod_cast hTotal
    norm_num at H ⊢
    exact H
  let x := fun j : Id n => ((b:ℝ)⁻¹^(l j)*(-3:ℝ)^(m j))
  let a := fun j : Id n => t*l j+11*m j
  let z := zn i K ((t:ℝ)/K) J l m
  have hb0 : b ≠ 0 := by rcases hb with rfl|rfl <;> simp [show q ≠ 0 by omega]
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hF := (bounds11 i).2.2.2.1
  have hx (j : Id n) : x j ≠ 0 := by
    unfold x
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Int.cast_ne_zero.mpr hb0))) (by positivity)
  have hz (j : Id n) : -1 ≤ z j ∧ z j ≤ 1 := by
    have hX : |abscissa l j| ≤ 1 := by
      unfold abscissa
      have hh : (l j:ℝ) ≤ 2 := by exact_mod_cast (show l j ≤ 2 by have := hl j;omega)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (l j)]
    have hY : ordinate K J m j ∈ Icc (-(D:ℝ)/2) ((D:ℝ)/2) := by
      unfold ordinate
      have hh : (m j:ℝ)+1 ≤ J := by exact_mod_cast hm j
      constructor
      · apply (le_div_iff₀ hK0).mpr
        linarith only [hJ,Nat.cast_nonneg (α:=ℝ) (m j)]
      · apply (div_le_iff₀ hK0).mpr
        linarith only [hJ,hh]
    exact nodeBounds11 i hX hY hiT
  have ha (j₁ j₂ : Id n) : (a j₂:ℝ)-a j₁ = (2*(F i:ℝ)*K)*(z j₂-z j₁) := by
    unfold a z zn abscissa ordinate
    push_cast
    field_simp
    ring
  have he (σ : Equiv.Perm (Id n)) :
      ∑ j, ((e (σ j)).1.val:ℝ)*log |x j| =
       -(dot e l σ:ℝ)*log q + (dot e m σ:ℝ)*log 3 := by
    have hp : |(b:ℝ)| = (q:ℝ) := by rcases hb with rfl|rfl <;> simp
    have hlog (j : Id n) : log |x j| = -(l j:ℝ)*log q + (m j:ℝ)*log 3 := by
      unfold x
      rw [abs_mul,abs_pow,abs_pow,abs_inv,hp,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3),
        log_mul (pow_ne_zero _ (inv_ne_zero hq0.ne')) (by positivity),log_pow,log_pow,log_inv]
      ring
    simp_rw [hlog,mul_add,sum_add_distrib,←mul_assoc,←sum_mul]
    unfold dot
    push_cast
    simp only [mul_neg,sum_neg_distrib,neg_mul]
  let Rbound := 24.36*K^2*log 2 - 15*K*log 2 - (dot e l τ:ℝ)*log q + (dot e m υ:ℝ)*log 3
  have hfact := factorialSum i hk hpf
  have htrans := transportConsts i hJ hAr e l m hl hm hi τ υ
  have hR (σ : Equiv.Perm (Id n)) :
      (∑ j, ((e (σ j)).1.val:ℝ)*log |x j|) +
      (∑ k : Fin 5, ((size n k:ℝ)*((size n k:ℝ)-1)/2*(log (2*(F i:ℝ)*K)-log 2-log (ρ:ℝ))
        -(size n k:ℝ)*log (1-(ρ:ℝ))-
        (∑ d ∈ degrees, (ρ:ℝ)^d/(d:ℝ)*(blockSum e σ (fun j => cheb d (z j)) k)^2)
        - ∑ f : Fin (size n k), log (f.val.factorial:ℝ))) ≤ Rbound := by
    rw [he]
    have hassign := assignment i hk hJ hiT e l m hl hm hi σ hCyr hCtr hpy hpt
    have hdiff1 : 0 ≤ (dot e l τ:ℝ)-dot e l σ := sub_nonneg.mpr (by exact_mod_cast hmax σ)
    have hdiff2 : 0 ≤ (dot e m σ:ℝ)-dot e m υ := sub_nonneg.mpr (by exact_mod_cast hmin σ)
    have hqdiff := mul_le_mul_of_nonneg_left hiA hdiff1
    have hb' : log 3 ≤ (B:ℝ)*log 2 := by
      norm_num [B]
      convert ratioLog20.2 using 1 <;> norm_num
    have hmdiff := mul_le_mul_of_nonneg_left hb' hdiff2
    have htransport : ((dot e l τ:ℝ)-dot e l σ)*log q+((dot e m σ:ℝ)-dot e m υ)*log 3 ≤
        (2*((D:ℝ)+3/5)*(A i:ℝ)+(cy:ℝ))*K^2*log 2+
        ((B:ℝ)*T26.centered e m σ-(A i:ℝ)*K*T26.centered e l σ)*log 2 := by
      have h := mul_le_mul_of_nonneg_right htrans h2.le
      unfold T26.centered at h ⊢
      dsimp [K] at h hqdiff hmdiff ⊢
      linarith only [h,hqdiff,hmdiff]
    have has := mul_le_mul_of_nonneg_right hassign hscale.le
    have E : (∑ k : Fin 5,∑ d : Fin 10,(ρ:ℝ)^(d.val+1)/((d.val+1:ℕ):ℝ)/log 2*
        (blockSum e σ (fun j => cheb (d.val+1) (z j)) k/K)^2)* (K^2*log 2) =
        ∑ k : Fin 5,∑ d ∈ degrees,(ρ:ℝ)^d/(d:ℝ)*(blockSum e σ (fun j => cheb d (z j)) k)^2 := by
      simp only [degrees,sum_map,degreeEmb,Function.Embedding.coeFn_mk,sum_mul]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro d _
      field_simp
    have EL : ((B:ℝ)*T26.centered e m σ-(A i:ℝ)*K*T26.centered e l σ)/K^2*(K^2*log 2) =
        ((B:ℝ)*T26.centered e m σ-(A i:ℝ)*K*T26.centered e l σ)*log 2 := by field_simp
    change ((_ / K^2) - (∑ k : Fin 5,∑ d : Fin 10,(ρ:ℝ)^(d.val+1)/((d.val+1:ℕ):ℝ)/log 2*
        (blockSum e σ (fun j => cheb (d.val+1) (z j)) k/K)^2))*_ ≤ _ at has
    rw [sub_mul,EL,E] at has
    have Htot : 2*((D:ℝ)+3/5)*(A i:ℝ)+(cy:ℝ)+(fac i:ℝ)+(par:ℝ)+85/30000+
        (tangent i:ℝ)-(offset i:ℝ)+fee i ≤ 24.36 := by
      unfold total at htot
      push_cast at htot
      unfold fee
      norm_num at htot ⊢
      linarith only [htot]
    have Htot' := mul_le_mul_of_nonneg_right Htot hscale.le
    have hg : (15:ℝ)*K*log 2 ≤ 15/30000*(K^2*log 2) := by
      have H := mul_le_mul_of_nonneg_right hK (show 0 ≤ K*log 2 by positivity)
      linarith only [H]
    simp_rw [sub_eq_add_neg,sum_add_distrib,sum_neg_distrib] at hfact ⊢
    unfold Rbound
    dsimp [K] at hfact has htransport Htot' hg ⊢
    linarith! only [hfact,has,htransport,Htot',hg]
  have hD : (inter e a x).det ≠ 0 := by
    have hCast : ((matB b t 11 e l m).det:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    rw [escalaB13V ℝ hb0] at hCast
    exact right_ne_zero_of_mul hCast
  have hlog := cotaGeneralM e a x z degrees (by decide : 0<5) hx
    (by norm_num [ρ]) (by norm_num [ρ]) (by positivity : 0<2*(F i:ℝ)*K) hz ha hD Rbound hR
  have h5 : log (5:ℝ) ≤ 3*log 2 := by
    have hh := log_le_log (by norm_num : (0:ℝ)<5) (by norm_num : (5:ℝ)≤2^3)
    rw [log_pow] at hh
    norm_num at hh
    exact hh
  have hLap := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 5*K by positivity)
  change log (|(inter e a x).det| * (q:ℝ)^(dot e l τ) / 3^(dot e m υ)) ≤ _
  rw [log_div (mul_ne_zero (abs_ne_zero.mpr hD) (pow_ne_zero _ hq0.ne')) (by positivity),
    log_mul (abs_ne_zero.mpr hD) (pow_ne_zero _ hq0.ne'),log_pow,log_pow]
  unfold Rbound at hlog
  push_cast at hlog
  dsimp [K] at hLap hlog ⊢
  linarith only [hLap,hlog]

end Cubic850.Momentos26.Cert11
#print axioms Cubic850.Momentos26.Cert11.techo_from_checks
