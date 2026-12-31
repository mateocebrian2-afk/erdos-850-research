import Cap43
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos850.N43
open Real Erdos850.N42
set_option maxHeartbeats 1000000

/-- Matveev 2000, Theorem 2.1: n=3, field Q, kappa=1, D=1. -/
noncomputable def matveevC : ℝ :=
  (16/6)*(Real.exp 1)^3*9*5*16^4*((3/2)*Real.exp 1)

noncomputable def matveevC0 : ℝ := 101/5+(11/2)*Real.log 3
noncomputable def matveevCoeff : ℝ := matveevC*matveevC0*Real.log 2*Real.log 3

/-- Exact rational-base specialization of the published theorem, with
    a (possibly larger) upper bound B for the weighted coefficient.
    Independence of the three logarithms follows from distinct primes.
    No rounding of the constants is included in this hypothesis. -/
def MatveevExact : Prop :=
  ∀ (p e T M : ℕ) (B : ℝ), p.Prime → 5≤p → 0<M → 1≤B →
    (e:ℝ)*Real.log 2≤B*Real.log p →
    (T:ℝ)*Real.log 3≤B*Real.log p →
    (M:ℝ)≤B →
    0<(e:ℝ)*Real.log 2-(T:ℝ)*Real.log 3-(M:ℝ)*Real.log p →
    -matveevCoeff*Real.log p*Real.log ((3/2)*Real.exp 1*B) <
      Real.log ((e:ℝ)*Real.log 2-(T:ℝ)*Real.log 3-(M:ℝ)*Real.log p)

theorem coefficientCap : matveevCoeff≤20000000000 := by
  have he : Real.exp 1≤11/4 := by linarith [Real.exp_one_lt_d9]
  have hl2 : Real.log 2≤7/10 := by linarith [Real.log_two_lt_d9]
  have hl3 : Real.log 3≤7/5 := by
    have H := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤2^2)
    rw [Real.log_pow] at H
    norm_num at H
    linarith
  have hC : matveevC≤700000000 := by
    calc
      _ ≤ (16/6:ℝ)*(11/4)^3*9*5*16^4*((3/2)*(11/4)) := by
        unfold matveevC
        gcongr
      _ ≤ _ := by norm_num
  have hC0 : matveevC0≤28 := by unfold matveevC0; linarith
  have hCpositive : 0≤matveevC := by unfold matveevC; positivity
  have hC0positive : 0≤matveevC0 := by
    unfold matveevC0
    have H := Real.log_nonneg (by norm_num : (1:ℝ)≤3)
    linarith
  have hl2p := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  have hl3p := Real.log_nonneg (by norm_num : (1:ℝ)≤3)
  calc
    _ ≤ (700000000:ℝ)*28*(7/10)*(7/5) := by
      unfold matveevCoeff
      gcongr
    _ ≤ _ := by norm_num

/-- The conservative constants in Weighted43 now follow inside Lean
    from the exact published specialization. -/
theorem roundMatveev (external : MatveevExact) : WeightedMatveev := by
  intro p e T M B hp hp5 hM hB he hT hMw hL
  have E := external p e T M B hp hp5 hM hB he hT hMw hL
  have hExp : Real.exp 1≤11/4 := by linarith [Real.exp_one_lt_d9]
  have hExp1 : 1≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hB0 : 0<B := by linarith
  have hP : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have harg : ((3/2:ℝ)*Real.exp 1*B)≤5*B :=
    mul_le_mul_of_nonneg_right (by linarith) hB0.le
  have hW := Real.log_le_log (by positivity : 0<(3/2:ℝ)*Real.exp 1*B) harg
  have hW0 : 0≤Real.log ((3/2)*Real.exp 1*B) := by
    apply Real.log_nonneg
    calc
      1 = (1:ℝ)*1 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  have H : matveevCoeff*Real.log p*Real.log ((3/2)*Real.exp 1*B)≤
      20000000000*Real.log p*Real.log (5*B) := by
    calc
      _ ≤ 20000000000*Real.log p*Real.log ((3/2)*Real.exp 1*B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coefficientCap hP) hW0
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
  have H' := neg_le_neg H
  linarith

theorem effectiveFromExact (weighted : MatveevExact) (superelliptic : SuperellipticInputs)
    {a b c d t u p q : ℕ} (hu : u=5 ∨ u=7) (hp : p.Prime) (hp101 : 101≤p)
    (hpo : Odd p) (ha : 2≤a) (hb : 1≤b) (hd : 3≤d) (hdb : d<b)
    (hc : 0<c) (ht : u<t) (htp : t<2*p) (htq : 3^t<q)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u) :
    b<1000000000000 ∧ d<1000000000000 ∧
      Real.log (c:ℝ)<(2:ℝ)^138*Real.log 2 :=
  effective43 (roundMatveev weighted) superelliptic hu hp hp101 hpo ha hb hd hdb hc ht htp htq H1 H2

end Erdos850.N43
#print axioms Erdos850.N43.coefficientCap
#print axioms Erdos850.N43.roundMatveev
#print axioms Erdos850.N43.effectiveFromExact
