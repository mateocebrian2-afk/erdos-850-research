import Grid34
import DualFin28
namespace Cubic850.N32.Corners34
open Finset Set Real Momentos26
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
noncomputable def zn {n : ℕ} (i : Fin 16) (T : ℝ) (l : Id7 n → Fin 4) (m : Id7 n → ℕ) (j : Id7 n) : ℝ :=
  (T*xcol (l j)+15*ordinate n (l j) (m j))/(2*(F i:ℝ))
noncomputable def fee (i : Fin 16) (p v : ℝ) : ℝ :=
  corners p v (fun r t => ∑ j : Fin 4,((trap i j (rval i r) (tval i t):ℝ)+(errY i j:ℝ)))+7*(errT i:ℝ)
theorem corners_sum_div {κ : Type*} [Fintype κ] (p v K : ℝ) (f : κ → Fin 2 → Fin 2 → ℝ) :
    (∑ j,corners p v (f j))/K = corners p v (fun r t => (∑ j,f j r t)/K) := by
  unfold corners mix
  simp only [mul_add,mul_assoc,sum_add_distrib,←mul_sum]
  ring


theorem assignment {n : ℕ} (hn : 334 ≤ n) (i : Fin 16) (H : Params i) (hcap : 1/(100*n:ℝ) ≤ (cap i:ℝ)) {p v : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (e : Index7 n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) (σ : Equiv.Perm (Id7 n)) :
    let K : ℝ := 100*n
    (∑ j,hrow (e (σ j)).1*((B:ℝ)*ordinate n (l j) (m j)-Ar (Rmix i p) (Tmix i v)*xcol (l j)))/K -
      (∑ k : Fin 7,∑ d : Fin 48,(ρ:ℝ)^(d.val+1)/((d.val+1:ℕ):ℝ)/log 2 *
        (blockSum e σ (fun j => cheb (d.val+1) (zn i (Tmix i v) l m j)) k/K)^2) ≤
    fee i p v-(offset i:ℝ)+(tangent i:ℝ) := by
  dsimp only
  let K : ℝ := 100*n
  have hK0 : 0 < K := by dsimp [K];positivity
  let Y j := ((m j:ℝ)-(heights n (l j)-1)/2)/K
  let Z := zn i (Tmix i v) l m
  have hU (k : Fin 7) (j : Id7 n) :
      hrow k*((B:ℝ)*ordinate n (l j) (m j)-Ar (Rmix i p) (Tmix i v)*xcol (l j))+(s i k:ℝ)+
      (∑ d : Fin 48,(lam i k d:ℝ)*cheb (d.val+1) (Z j)) ≤ corners p v (fun r t => envR i (l j) (rval i r) (tval i t) (Y j))+(errT i:ℝ) :=
    pointCorners i H k (l j) (ordinateBound hn (l j) (hm j)) hp hv
  have HH := dualScaled e σ (fun d : Fin 48 => d.val+1) Z
    (fun j => (B:ℝ)*ordinate n (l j) (m j)-Ar (Rmix i p) (Tmix i v)*xcol (l j))
    (fun j => corners p v (fun r t => envR i (l j) (rval i r) (tval i t) (Y j))+(errT i:ℝ)) hrow
    (fun k => (s i k:ℝ))
    (fun d => (ρ:ℝ)^(d.val+1)/((d.val+1:ℕ):ℝ)/log 2)
    (fun k d => (lam i k d:ℝ)) hK0 (fun d => by unfold ρ;push_cast;positivity) hU
  have hlog : log 2 ≤ (Ug:ℝ) := by norm_num [Ug];linarith only [log_two_lt_d9]
  have hTan :
      (∑ k : Fin 7,∑ d : Fin 48,(lam i k d:ℝ)^2/
        (4*((ρ:ℝ)^(d.val+1)/((d.val+1:ℕ):ℝ)/log 2))) ≤ (tangent i:ℝ) := by
    unfold tangent
    push_cast
    apply sum_le_sum;intro k hk
    apply sum_le_sum;intro d hd
    have hpos : 0 < (log (2:ℝ)) := log_pos (by norm_num)
    have hρ : 0 < (ρ:ℝ) := by norm_num [ρ]
    have hdeg : 0 < ((d.val+1:ℕ):ℝ) := by positivity
    have E : (lam i k d:ℝ)^2/(4*((ρ:ℝ)^(d.val+1)/((d.val+1:ℕ):ℝ)/log 2)) =
        (lam i k d:ℝ)^2*((d.val+1:ℕ):ℝ)*log 2/(4*(ρ:ℝ)^(d.val+1)) := by field_simp <;> ring
    push_cast at E
    rw [E]
    push_cast
    gcongr
  have hOff : (∑ k : Fin 7,(sizes n k:ℝ)*(s i k:ℝ))/K = (offset i:ℝ) := by
    unfold offset
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro k hk'
    rw [sizesAlpha]
    change (aq k:ℝ)*K*(s i k:ℝ)/K=_
    field_simp
  have hg (r t : Fin 2) : (∑ j,envR i (l j) (rval i r) (tval i t) (Y j))/K ≤
      ∑ j : Fin 4,((trap i j (rval i r) (tval i t):ℝ)+(errY i j:ℝ)) := by
    apply sumGrid hn i H hcap l m hm hi
    have hh := (bounds i).2.1.le
    fin_cases t
    · exact ⟨le_rfl,hh⟩
    · exact ⟨hh,le_rfl⟩
  rw [hOff] at HH
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at HH
  have hcount : ((700*n:ℕ):ℝ)*(errT i:ℝ)/K = 7*(errT i:ℝ) := by
    push_cast
    have E : (700:ℝ)*(n:ℝ)=7*K := by dsimp [K];ring
    rw [E]
    field_simp
  rw [add_div,hcount] at HH
  have hg' : (∑ j,corners p v (fun r t => envR i (l j) (rval i r) (tval i t) (Y j)))/K ≤
      corners p v (fun r t => ∑ j : Fin 4,((trap i j (rval i r) (tval i t):ℝ)+(errY i j:ℝ))) := by
    rw [corners_sum_div]
    exact corners_mono hp hv hg
  refine HH.trans ?_
  unfold fee
  linarith only [hg',hTan]

end Cubic850.N32.Corners34
