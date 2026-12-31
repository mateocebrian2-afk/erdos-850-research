import MatveevNumeric56
namespace Stage56
open Stage55
set_option maxHeartbeats 0

noncomputable def X56 (s : Input55) : ℝ := 2^s.a*(s.p:ℝ)^s.b
noncomputable def Y56 (s : Input55) : ℝ := 2^s.C*(s.p:ℝ)^s.d
noncomputable def L56 (s : Input55) : ℝ :=
  Real.log (Y56 s)-Real.log (3^(E55 s)*(X56 s)^s.u)

theorem pReal56 (s : Input55) : (100000000:ℝ)<s.p := by exact_mod_cast s.pmin
theorem XPos56 (s : Input55) : 0<X56 s := by unfold X56;have := pReal56 s;positivity
theorem YPos56 (s : Input55) : 0<Y56 s := by unfold Y56;have := pReal56 s;positivity

theorem Xlarge56 (s : Input55) : (s.p:ℝ)≤X56 s := by
  have hp : (1:ℝ)≤s.p := by linarith [pReal56 s]
  have hb : (s.p:ℝ)≤(s.p:ℝ)^s.b := by
    simpa using pow_le_pow_right₀ hp (show 1≤s.b by have := s.bpos;omega)
  unfold X56
  have h2 : (1:ℝ)≤2^s.a := one_le_pow₀ (by norm_num)
  nlinarith [show 0≤(s.p:ℝ)^s.b by positivity]

theorem realEq56 (s : Input55) :
    3^(E55 s)*(X56 s+1)^s.u=Y56 s+1 := by
  unfold E55 X56 Y56
  exact_mod_cast equationLink55 s.p s.q s.a s.b s.C s.d s.t s.u s.tu s.eqLeft s.eqRight

theorem powGap56 (x : ℝ) (hx : 1≤x) (u : Nat) (hu : u=5 ∨ u=7) :
    x^u+1 < (x+1)^u := by
  have h0 : 0≤x := by linarith
  rcases hu with rfl|rfl <;>
    nlinarith [pow_nonneg h0 2,pow_nonneg h0 3,pow_nonneg h0 4,pow_nonneg h0 5,pow_nonneg h0 6]

theorem Ylower56 (s : Input55) : 3^(E55 s)*(X56 s)^s.u<Y56 s := by
  have hx : 1≤X56 s := (by linarith [pReal56 s] : (1:ℝ)≤s.p).trans (Xlarge56 s)
  have hg := powGap56 (X56 s) hx s.u s.uSmall
  have h3 : (1:ℝ)≤3^(E55 s) := one_le_pow₀ (by norm_num)
  have H := mul_lt_mul_of_pos_left hg (by positivity : (0:ℝ)<3^(E55 s))
  rw [realEq56] at H
  linarith

theorem LPositive56 (s : Input55) : 0<L56 s := by
  have hx := XPos56 s
  have H := Real.log_lt_log (show (0:ℝ)<3^(E55 s)*(X56 s)^s.u by positivity) (Ylower56 s)
  exact sub_pos.mpr H

theorem LUpper56 (s : Input55) : L56 s < 7/X56 s := by
  have hx := XPos56 s
  have hY := YPos56 s
  have hYupper : Y56 s < 3^(E55 s)*(X56 s+1)^s.u := by rw [realEq56];linarith
  have H := Real.log_lt_log hY hYupper
  have hU : (s.u:ℝ)≤7 := by
    rcases s.uSmall with h|h <;> rw [h] <;> norm_num
  have hu0 : 0<(s.u:ℝ) := by
    rcases s.uSmall with h|h <;> rw [h] <;> norm_num
  have hE : (0:ℝ)<3^(E55 s) := by positivity
  have hXpow : 0<(X56 s)^s.u := by positivity
  have hXplus : 0<(X56 s+1)^s.u := by positivity
  simp only [Real.log_mul (ne_of_gt hE) (ne_of_gt hXplus),Real.log_pow] at H
  have hbase : Real.log (3^(E55 s)*(X56 s)^s.u)
      =Real.log (3^(E55 s))+(s.u:ℝ)*Real.log (X56 s) := by
    simp only [Real.log_mul (ne_of_gt hE) (ne_of_gt hXpow),Real.log_pow]
  have hlog : Real.log (X56 s+1)-Real.log (X56 s)≤1/X56 s := by
    have H := Real.log_le_sub_one_of_pos (show 0<(X56 s+1)/X56 s by positivity)
    rw [Real.log_div (by positivity) (ne_of_gt hx)] at H
    have hq : (X56 s+1)/X56 s-1=1/X56 s := by field_simp <;> ring
    rwa [hq] at H
  have hmul := mul_le_mul_of_nonneg_left hlog hu0.le
  have hmul' := mul_le_mul_of_nonneg_right hU (by positivity : 0≤1/X56 s)
  unfold L56
  rw [hbase,Real.log_pow]
  calc
    _ < (s.u:ℝ)*(Real.log (X56 s+1)-Real.log (X56 s)) := by linarith only [H]
    _ ≤ (s.u:ℝ)*(1/X56 s) := hmul
    _ ≤ 7/X56 s := by simpa [div_eq_mul_inv] using hmul' 

theorem logX56 (s : Input55) :
    Real.log (X56 s)=(s.a:ℝ)*Real.log 2+(s.b:ℝ)*Real.log s.p := by
  unfold X56
  have hp := pReal56 s
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]

theorem logUpper56 (s : Input55) : Real.log (L56 s)≤(1-(s.b:ℝ))*Real.log s.p := by
  have H := Real.log_lt_log (LPositive56 s) (LUpper56 s)
  rw [Real.log_div (by norm_num) (ne_of_gt (XPos56 s)),logX56] at H
  have hp := pReal56 s
  have H7 : Real.log 7<Real.log s.p := Real.log_lt_log (by norm_num) (by linarith)
  have ha0 : (0:ℝ)≤s.a := by positivity
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [mul_nonneg ha0 h2]

theorem actualMatveevLog56 (s : Input55)
    (hLower : -(matveevK56*Real.log s.p*Real.log (18*Real.exp 1*(s.b:ℝ)))<Real.log (L56 s)) :
    (s.b:ℝ)<1+13100000000*Real.log (60*(s.b:ℝ)) :=
  matveevLogInequality56 s.p s.b (L56 s) (by linarith [pReal56 s])
    (by exact_mod_cast (show 1≤s.b by have := s.bpos;omega)) (LPositive56 s) (logUpper56 s) hLower

theorem arithmeticClosureFromMatveev56 (s : Input55) (hc : FiniteChecks56)
    (hLower : -(matveevK56*Real.log s.p*Real.log (18*Real.exp 1*(s.b:ℝ)))<Real.log (L56 s)) : False :=
  arithmeticClosureFromLog56 s hc (actualMatveevLog56 s hLower)
end Stage56
#print axioms Stage56.LPositive56
#print axioms Stage56.LUpper56
#print axioms Stage56.logUpper56
#print axioms Stage56.actualMatveevLog56
#print axioms Stage56.arithmeticClosureFromMatveev56
