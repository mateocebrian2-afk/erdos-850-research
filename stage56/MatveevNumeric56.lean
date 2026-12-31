import Cap56
namespace Stage56
open Stage55
set_option maxHeartbeats 0

noncomputable def matveevC56 : ℝ := (16/6)*Real.exp 1^3*9*5*16^4*(3*Real.exp 1/2)
noncomputable def matveevC056 : ℝ := 101/5+(11/2)*Real.log 3
noncomputable def matveevK56 : ℝ := matveevC56*matveevC056*Real.log 2*Real.log 3

theorem logThreeUpper56 : Real.log 3 < 11/10 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have H := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤11/10 by norm_num) 6
  apply lt_of_lt_of_le _ H
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem matveevKPos56 : 0<matveevK56 := by
  unfold matveevK56 matveevC56 matveevC056
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  positivity

theorem matveevKUpper56 : matveevK56<13100000000 := by
  have he : Real.exp 1≤272/100 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.log 2≤347/500 := by linarith [Real.log_two_lt_d9]
  have h3 : Real.log 3≤11/10 := logThreeUpper56.le
  have hp : Real.exp 1^3≤(272/100:ℝ)^3 := pow_le_pow_left₀ (Real.exp_pos _).le he _
  have hC : matveevC56≤(16/6)*(272/100:ℝ)^3*9*5*16^4*(3*(272/100)/2) := by
    unfold matveevC56
    gcongr
  have hC0 : matveevC056≤101/5+(11/2)*(11/10:ℝ) := by unfold matveevC056; linarith
  have hK : matveevK56≤((16/6)*(272/100:ℝ)^3*9*5*16^4*(3*(272/100)/2))*
        (101/5+(11/2)*(11/10))*(347/500)*(11/10) := by
    unfold matveevK56
    have hc : 0<matveevC56 := by unfold matveevC56;positivity
    have hc0 : 0<matveevC056 := by
      unfold matveevC056
      have := Real.log_pos (by norm_num : (1:ℝ)<3)
      positivity
    have hp2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hp3 := Real.log_pos (by norm_num : (1:ℝ)<3)
    gcongr
  exact lt_of_le_of_lt hK (by norm_num)

/-- A named external weighted Matveev lower estimate, together with
    a proved upper estimate, gives the exact logarithmic inequality.
    This theorem does not assert Matveev as an internal Lean axiom. -/
theorem matveevLogInequality56 (p b L : ℝ)
    (hp : 1<p) (hb : 1≤b) (hL : 0<L)
    (hupper : Real.log L≤(1-b)*Real.log p)
    (hlower : -(matveevK56*Real.log p*Real.log (18*Real.exp 1*b))<Real.log L) :
    b<1+13100000000*Real.log (60*b) := by
  have hpl := Real.log_pos hp
  have he : 18*Real.exp 1<60 := by linarith [Real.exp_one_lt_d9]
  have hbpos : 0<b := by linarith
  have harg : 18*Real.exp 1*b<60*b := mul_lt_mul_of_pos_right he hbpos
  have hargpos : 0<18*Real.exp 1*b := by positivity
  have hloglt : Real.log (18*Real.exp 1*b)<Real.log (60*b) := Real.log_lt_log hargpos harg
  have hlogpos : 0<Real.log (18*Real.exp 1*b) := by
    apply Real.log_pos
    have he1 : 1<Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  have hK := matveevKUpper56
  have hprod : matveevK56*Real.log (18*Real.exp 1*b) <
        13100000000*Real.log (60*b) :=
    (mul_lt_mul_of_pos_right hK hlogpos).trans (mul_lt_mul_of_pos_left hloglt (by norm_num))
  have hbound : -(matveevK56*Real.log (18*Real.exp 1*b))*Real.log p < (1-b)*Real.log p := by
    calc
      _ = -(matveevK56*Real.log p*Real.log (18*Real.exp 1*b)) := by ring
      _ < Real.log L := hlower
      _ ≤ _ := hupper
  have hcancel := (mul_lt_mul_right hpl).mp hbound
  linarith
end Stage56
#print axioms Stage56.logThreeUpper56
#print axioms Stage56.matveevKUpper56
#print axioms Stage56.matveevLogInequality56
