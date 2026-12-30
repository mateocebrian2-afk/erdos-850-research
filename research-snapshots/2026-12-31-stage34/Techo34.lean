import Params34
import Transport33
import CornerBound34
import CotaGeneral27
namespace Cubic850.N32.Corners34
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
open Real Finset Set Momentos26 N30

def degreeEmb : Fin 48 ↪ ℕ := ⟨fun d => d.val+1, fun a b h => Fin.ext (by change a.val+1=b.val+1 at h;omega)⟩
def degrees : Finset ℕ := univ.map degreeEmb

theorem techoSlab {n t q : ℕ} {β : ℤ} (hn : 334 ≤ n)
    (hq : 1 < q) (hb : β=(q:ℤ) ∨ β=-(q:ℤ))
    (i : Fin 16) (hPar : Params i) (hcap : 1/(100*n:ℝ)≤(cap i:ℝ))
    (hTotal : ∀ r v : Fin 2,total i (rval i r) (tval i v) ≤ 71.10405+1.209*(rval i r-11.69))
    {p v : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hTv : Tmix i v=(t:ℝ)/(100*n:ℝ))
    (hAr : 0 ≤ Ar (Rmix i p) (Tmix i v))
    (hiA : log q ≤ Ar (Rmix i p) (Tmix i v)*(100*n:ℝ)*log 2)
    (e : Index7 n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j)))
    (hd : (N27.mat β t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0)
    (τ : Equiv.Perm (Id7 n))
    (hmax : ∀ σ,dotAny e (fun j => (l j).val) σ ≤ dotAny e (fun j => (l j).val) τ) :
    log |(inter e (fun j => t*(l j).val+15*(shifts n (l j)+m j))
        (fun j => (β:ℝ)⁻¹^((l j).val)*(-3:ℝ)^(shifts n (l j)+m j))).det|+
        (dotAny e (fun j => (l j).val) τ:ℝ)*log q-52.5*(100*n:ℝ)*log 3 ≤
      (71.10405+1.209*(Rmix i p-11.69))*(100*n:ℝ)^2*log 2 := by
  let K : ℝ := 100*n
  have hK : 33400 ≤ K := by
    have HN : 334≤(n:ℝ) := by exact_mod_cast hn
    dsimp [K]
    linarith
  have hK0 : 0 < K := by linarith
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hscale : 0 < K^2*log 2 := by positivity
  have hpf (k : Fin 7) : 1 ≤ (F i:ℝ)/(aq k:ℝ) ∧
      ((F i:ℝ)/(aq k:ℝ))^100000 ≤ (2:ℝ)^(logpowers i k) :=
    ⟨by exact_mod_cast (hPar.2.2.2.2.2 k).1,by exact_mod_cast (hPar.2.2.2.2.2 k).2.1⟩
  have hiT : (t:ℝ)/K ∈ Icc (low i:ℝ) (high i:ℝ) := by
    rw [←hTv,Tmix_eq]
    have hh := (bounds i).2.1.le
    constructor
    · have h := mix_mono hv (le_refl (low i:ℝ)) hh
      unfold mix at h ⊢
      linarith
    · have h := mix_mono hv hh (le_refl (high i:ℝ))
      unfold mix at h ⊢
      linarith
  let L : Id7 n → ℕ := fun j => (l j).val
  let M : Id7 n → ℕ := fun j => shifts n (l j)+m j
  let x := fun j : Id7 n => ((β:ℝ)⁻¹^(L j)*(-3:ℝ)^(M j))
  let a := fun j : Id7 n => t*L j+15*M j
  let z := zn i (Tmix i v) l m
  have hb0 : β ≠ 0 := by rcases hb with rfl|rfl <;> simp [show q ≠ 0 by omega]
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hF := (bounds i).2.2.2.1
  have hx (j : Id7 n) : x j ≠ 0 := by
    unfold x
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Int.cast_ne_zero.mpr hb0))) (by positivity)
  have hz (j : Id7 n) : -1 ≤ z j ∧ z j ≤ 1 :=
    nodeBounds i (l j) (ordinateBound hn (l j) (hm j)) (by rw [hTv]; exact hiT)
  have ha (j₁ j₂ : Id7 n) : (a j₂:ℝ)-a j₁ = (2*(F i:ℝ)*K)*(z j₂-z j₁) := by
    have hc' (j : Id7 n) : (M j:ℝ)=K*(ordinate n (l j) (m j)+103/100)+5/2 := by
      have hh := centerIdentity hn (l j) (m j)
      unfold M ordinate ycol
      push_cast
      change _ = K*((cq (l j):ℝ)-103/100+((m j:ℝ)-(heights n (l j)-1)/2)/K+103/100)+5/2
      change _ = K*((cq (l j):ℝ)+((m j:ℝ)-(heights n (l j)-1)/2)/K)+5/2 at hh
      linarith only [hh]
    unfold a z zn xcol
    rw [hTv]
    push_cast
    rw [hc',hc']
    dsimp [L]
    field_simp
    ring
  have he (σ : Equiv.Perm (Id7 n)) :
      ∑ j, ((e (σ j)).1.val:ℝ)*log |x j| =
       -(dotAny e L σ:ℝ)*log q + (dotAny e M σ:ℝ)*log 3 := by
    have hp : |(β:ℝ)| = (q:ℝ) := by rcases hb with rfl|rfl <;> simp
    have hlog (j : Id7 n) : log |x j| = -(L j:ℝ)*log q + (M j:ℝ)*log 3 := by
      unfold x
      rw [abs_mul,abs_pow,abs_pow,abs_inv,hp,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3),
        log_mul (pow_ne_zero _ (inv_ne_zero hq0.ne')) (by positivity),log_pow,log_pow,log_inv]
      ring
    simp_rw [hlog,mul_add,sum_add_distrib,←mul_assoc,←sum_mul]
    unfold dotAny
    push_cast
    simp only [mul_neg,sum_neg_distrib,neg_mul]
    simp_rw [mul_comm]
  let Rbound := (71.10405+1.209*(Rmix i p-11.69))*K^2*log 2-21*K*log 2-(dotAny e L τ:ℝ)*log q+52.5*K*log 3
  have hfact := factorialSum i hn hcap hpf
  have hR (σ : Equiv.Perm (Id7 n)) :
      (∑ j, ((e (σ j)).1.val:ℝ)*log |x j|) +
      (∑ k : Fin 7, ((sizes n k:ℝ)*((sizes n k:ℝ)-1)/2*(log (2*(F i:ℝ)*K)-log 2-log (ρ:ℝ))
        -(sizes n k:ℝ)*log (1-(ρ:ℝ))-
        (∑ d ∈ degrees, (ρ:ℝ)^d/(d:ℝ)*(blockSum e σ (fun j => cheb d (z j)) k)^2)
        - ∑ f : Fin (sizes n k), log (f.val.factorial:ℝ))) ≤ Rbound := by
    rw [he]
    have hassign := assignment hn i hPar hcap hp hv e l m hm hi σ
    have htransport := Revision33.transportShiftUpper hn e l m hm hi σ τ hmax (q:ℝ) (Ar (Rmix i p) (Tmix i v)) hAr hiA
    have has := mul_le_mul_of_nonneg_right hassign hscale.le
    have E : (∑ k : Fin 7,∑ d : Fin 48,(ρ:ℝ)^(d.val+1)/((d.val+1:ℕ):ℝ)/log 2*
        (blockSum e σ (fun j => cheb (d.val+1) (z j)) k/K)^2)* (K^2*log 2) =
        ∑ k : Fin 7,∑ d ∈ degrees,(ρ:ℝ)^d/(d:ℝ)*(blockSum e σ (fun j => cheb d (z j)) k)^2 := by
      simp only [degrees,sum_map,degreeEmb,Function.Embedding.coeFn_mk,sum_mul]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro d _
      field_simp
    let W := (∑ j,hrow (e (σ j)).1*((B:ℝ)*ordinate n (l j) (m j)-Ar (Rmix i p) (Tmix i v)*xcol (l j)))
    have EL : W/K*(K^2*log 2)=K*W*log 2 := by field_simp
    change (W/K - (∑ k : Fin 7,∑ d : Fin 48,(ρ:ℝ)^(d.val+1)/((d.val+1:ℕ):ℝ)/log 2*
        (blockSum e σ (fun j => cheb (d.val+1) (z j)) k/K)^2))*_ ≤ _ at has
    rw [sub_mul,EL,E] at has
    have hB : (B:ℝ)=1.584964 := by norm_num [B]
    rw [←hB] at htransport
    change ((dotAny e L τ:ℝ)-dotAny e L σ)*log q+(dotAny e M σ:ℝ)*log 3-52.5*K*log 3 ≤
      K*W*log 2+(10.0304*Ar (Rmix i p) (Tmix i v)+3*7.21075*(B:ℝ)+0.000041)*K^2*log 2 at htransport
    have Htot : 10.0304*Ar (Rmix i p) (Tmix i v)+3*7.21075*(B:ℝ)+0.000041+(fac i:ℝ)+(par:ℝ)+77*(cap i:ℝ)+
        (tangent i:ℝ)-(offset i:ℝ)+fee i p v ≤ 71.10405+1.209*(Rmix i p-11.69) := by
      have hh := cornerBound i hp hv hTotal
      unfold fee
      linarith only [hh]
    have Htot' := mul_le_mul_of_nonneg_right Htot hscale.le
    have hg : (21:ℝ)*K*log 2 ≤ 21*(cap i:ℝ)*(K^2*log 2) := by
      have H := mul_le_mul_of_nonneg_right hcap (show 0 ≤ 21*(K^2*log 2) by positivity)
      change 1/K*(21*(K^2*log 2)) ≤ _ at H
      have hE : 1/K*(21*(K^2*log 2))=21*K*log 2 := by field_simp
      rw [hE] at H
      linarith only [H]
    simp_rw [sub_eq_add_neg,sum_add_distrib,sum_neg_distrib] at hfact ⊢
    unfold Rbound
    change _ ≤ K^2*log 2*((fac i:ℝ)+(par:ℝ)+56*(cap i:ℝ)) at hfact
    linarith! only [hfact,has,htransport,Htot',hg]
  have hD : (inter e a x).det ≠ 0 := by
    have hCast : ((N27.mat β t 15 e L M).det:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    rw [clearDenom ℝ hb0] at hCast
    exact right_ne_zero_of_mul hCast
  have hlog := cotaGeneralM e a x z degrees (by decide : 0<7) hx
    (by norm_num [ρ]) (by norm_num [ρ]) (by positivity : 0<2*(F i:ℝ)*K) hz ha hD Rbound hR
  have h7 : log (7:ℝ) ≤ 3*log 2 := by
    have hh := log_le_log (by norm_num : (0:ℝ)<7) (by norm_num : (7:ℝ)≤2^3)
    rw [log_pow] at hh
    norm_num at hh
    exact hh
  have hLap := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 7*K by positivity)
  change log |(inter e a x).det|+(dotAny e L τ:ℝ)*log q-52.5*K*log 3 ≤ _
  unfold Rbound at hlog
  push_cast at hlog
  dsimp [K] at hLap hlog ⊢
  linarith only [hLap,hlog]

end Cubic850.N32.Corners34
#print axioms Cubic850.N32.Corners34.techoSlab
