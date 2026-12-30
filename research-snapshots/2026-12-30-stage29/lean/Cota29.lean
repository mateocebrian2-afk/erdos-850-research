import Cuatro29
namespace Cubic850.N29
open Finset Real N13V Matrix

theorem matEq {n t u : ℕ} (e : Index n) (l m : Id n → ℕ) (B : ℤ) :
    N27.mat B t u e l m = matB B t u e l m := by
  ext i j : 1
  simp only [N27.mat,matB,E24.interp,of_apply]
  ring

theorem fourArithmetic {n t c : ℕ} (e : Index n) (l m : Id n → ℕ) (B : ℤ)
    (hk : 30000 ≤ 5*n) (hc : 46*n ≤ c)
    (hl : ∀ j,l j < 4) (hm : ∀ j,m j < gridHeight 5 (5*n) 4)
    (hi : Function.Injective (fun j => (l j,m j))) (hB : B ≠ 0) (ho : Odd B)
    (hcon : B^15*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (hd : (matB B t 15 e l m).det ≠ 0) :
    ∃ (τ υ : Equiv.Perm (Id n)) (D : ℤ),
      (∀ σ,dot e l σ ≤ dot e l τ) ∧ (∀ σ,dot e m υ ≤ dot e m σ) ∧ D ≠ 0 ∧
      (matB B t 15 e l m).det =
        B^((∑ j, l j*(5-1))-dot e l τ)*(-3:ℤ)^(dot e m υ)*D ∧
      |(D:ℝ)| = |(matBR B t 15 e l m).det| * |(B:ℝ)|^(dot e l τ)/3^(dot e m υ) ∧
      22.44*(5*n:ℝ)^2*log 2 ≤ log |(D:ℝ)| := by
  obtain ⟨τ,υ,D,ha,hb,hD,hmat,habs,_⟩ := normalB27 hB hd (by decide : 0<4) hl
  let a := (∑ j, l j*(5-1))-dot e l τ
  let b := dot e m υ
  have ha' (σ : Equiv.Perm (Id n)) : a ≤ N27.L l (fun j => (e (σ j)).1) := by
    have hh := dotB13V_sum e l σ
    have hh' := ha σ
    change (∑ j, l j*(5-1))-dot e l τ ≤ ∑ j, l j*(5-1-(e (σ j)).1.val)
    omega
  have hb' (σ : Equiv.Perm (Id n)) : b ≤ N27.P m (fun j => (e (σ j)).1) := by
    simpa only [b,N27.P,dot,Nat.mul_comm] using hb σ
  have hdn : (N27.mat B t 15 e l m).det ≠ 0 := by rwa [matEq]
  obtain ⟨D',hD',_,h3,h5⟩ := fourPrime e l m B hk hl hm hi hB hdn a b ha' hb'
  rw [matEq] at hD'
  have hEq : D = D' := by
    apply mul_left_cancel₀ (a:=B^a*(-3:ℤ)^b) (by exact mul_ne_zero (pow_ne_zero _ hB) (by positivity))
    exact hmat.symm.trans hD'
  rw [←hEq] at h3 h5
  refine ⟨τ,υ,D,ha,hb,hD,hmat,habs,?_⟩
  let Z := B^a*(-3:ℤ)^b
  have hZ : Odd Z := ho.pow.mul ((show Odd (-3:ℤ) by exact ⟨-2,by norm_num⟩).pow)
  obtain ⟨s,z,hd',hlo⟩ := binaria13 ho (by decide : Odd (15:ℕ)) hcon e l m hk hc
  rw [hmat] at hd'
  have hcomb := combine35 hZ hD hd'
  have hlog3 := ratioLog20.1
  have hlog5 : 2.32*log 2 ≤ log 5 := by
    have h : (2:ℝ)^58 ≤ (5:ℝ)^25 := by norm_num
    have hh := log_le_log (by positivity : 0 < (2:ℝ)^58) h
    rw [log_pow,log_pow] at hh
    norm_num at hh
    linarith
  have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hl3 := mul_le_mul_of_nonneg_right hlog3 (show 0 ≤ (padicValNat 3 D.natAbs:ℝ) by positivity)
  have hl5 := mul_le_mul_of_nonneg_right hlog5 (show 0 ≤ (padicValNat 5 D.natAbs:ℝ) by positivity)
  have hv3 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1.584*log 2 by positivity)
  have hv5 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 2.32*log 2 by positivity)
  have hv2 := mul_le_mul_of_nonneg_right hlo h2
  have hn : 0 ≤ (5*n:ℝ)^2*log 2 := by positivity
  norm_num only [Nat.cast_ofNat] at hcomb
  linarith! only [hcomb,hl3,hl5,hv3,hv5,hv2,hn]

/-- Every solution in the unresolved u=15 descending branch supplies a
nonzero normalized 4-column minor with this new lower estimate. -/
theorem preparedFour15 {p q a b c d t : ℕ} (s : Baja23 p q a b c d t 15) :
    let n := c/46
    ∃ (B : ℤ) (e : Index n) (l m : Id n → ℕ) (τ υ : Equiv.Perm (Id n)),
      30000 ≤ 5*n ∧ (B=(q:ℤ) ∨ B=-(q:ℤ)) ∧ (∀ j,l j < 4) ∧
      (∀ j,m j < gridHeight 5 (5*n) 4) ∧ Function.Injective (fun j => (l j,m j)) ∧
      (matB B t 15 e l m).det ≠ 0 ∧
      (∀ σ,dot e l σ ≤ dot e l τ) ∧ (∀ σ,dot e m υ ≤ dot e m σ) ∧
      22.44*(5*n:ℝ)^2*log 2 ≤
        log (|(matBR B t 15 e l m).det| * (q:ℝ)^(dot e l τ)/3^(dot e m υ)) := by
  intro n
  obtain ⟨hc,htu,hz,B,w,hB,ho,hm,hw,he⟩ := s.altos26 (by decide)
  have hq : 13 < q := by have := s.umbral.2.1;omega
  obtain ⟨hk,hc',_,_⟩ := limits26 hc hw (by decide) hq he hz
  have hn : 0 < n := by unfold n;omega
  obtain ⟨e⟩ := index13V n
  have hB0 : B ≠ 0 := by rcases hB with rfl|rfl <;> simp [s.hq.ne_zero]
  have hBabs : |(B:ℝ)| = (q:ℝ) := by rcases hB with rfl|rfl <;> simp
  obtain ⟨l,m,hl,hmm,hi,hd⟩ := menorIntBH (H:=4) hB0 htu (by decide) (by decide) hn e
  obtain ⟨τ,υ,D,hmax,hmin,hD,hmat,habs,hlo⟩ :=
    fourArithmetic e l m B hk hc' hl hmm hi hB0 ho hm hd
  rw [hBabs] at habs
  rw [habs] at hlo
  exact ⟨B,e,l,m,τ,υ,hk,hB,hl,hmm,hi,hd,hmax,hmin,hlo⟩

end Cubic850.N29
#print axioms Cubic850.N29.fourArithmetic
#print axioms Cubic850.N29.preparedFour15
