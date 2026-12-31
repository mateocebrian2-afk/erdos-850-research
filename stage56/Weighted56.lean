import AnalyticUpper56
namespace Stage56
open Stage55
set_option maxHeartbeats 3000000

def e56 (s : Input55) : Nat := s.C-s.a*s.u
def M56 (s : Input55) : Nat := s.b*s.u-s.d

theorem uBounds56 (s : Input55) : 5≤s.u ∧ s.u≤7 := by
  rcases s.uSmall with h|h <;> omega
theorem MPos56 (s : Input55) : 0<M56 s := by
  have H := Nat.le_mul_of_pos_right s.b (by have := (uBounds56 s).1;omega : 0<s.u)
  unfold M56
  have := s.db
  omega

theorem ePos56 (s : Input55) : 0<e56 s := by
  by_contra! h
  have hc : s.C≤s.a*s.u := by unfold e56 at h;omega
  have hd : s.d≤s.b*s.u := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp (MPos56 s))
  have hp := pReal56 s
  have hy : Y56 s≤(X56 s)^s.u := by
    unfold Y56 X56
    rw [mul_pow,←pow_mul,←pow_mul]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hc)
      (pow_le_pow_right₀ (by linarith : (1:ℝ)≤s.p) hd) (by positivity) (by positivity)
  have h3 : (1:ℝ)≤3^(E55 s) := one_le_pow₀ (by norm_num)
  have H : (X56 s)^s.u≤3^(E55 s)*(X56 s)^s.u := by
    have := XPos56 s
    nlinarith [show 0≤(X56 s)^s.u by positivity]
  exact (not_lt_of_ge (hy.trans H)) (Ylower56 s)

theorem weightedLinear56 (s : Input55) :
    L56 s=(e56 s:ℝ)*Real.log 2-(E55 s:ℝ)*Real.log 3-(M56 s:ℝ)*Real.log s.p := by
  have hp := pReal56 s
  have hx := XPos56 s
  have he : s.a*s.u≤s.C := (Nat.sub_pos_iff_lt.mp (ePos56 s)).le
  have hm : s.d≤s.b*s.u := (Nat.sub_pos_iff_lt.mp (MPos56 s)).le
  unfold L56 Y56 e56 M56
  simp only [Real.log_mul (show (2:ℝ)^s.C≠0 by positivity) (show (s.p:ℝ)^s.d≠0 by positivity),
    Real.log_mul (show (3:ℝ)^E55 s≠0 by positivity) (show (X56 s)^s.u≠0 by positivity),Real.log_pow,
    logX56,Nat.cast_sub he,Nat.cast_sub hm,Nat.cast_mul]
  ring

theorem EPositive56 (s : Input55) : 0<E55 s := by
  by_contra! h
  have he : s.t=s.u := by unfold E55 at h;have := s.tu;omega
  have H := s.copTU
  rw [he,Nat.Coprime, Nat.gcd_self] at H
  have := (uBounds56 s).1
  omega

theorem aPowBound56 (s : Input55) (ht : s.t<2*s.p) : 2^s.a≤s.p^2 := by
  have hE := EPositive56 s
  have hd := Nat.le_of_dvd hE s.dyadic
  have heq : s.a=(s.a-2)+2 := by have := s.ha;omega
  have hpow : 2^s.a=4*2^(s.a-2) := by
    conv_lhs => rw [heq,pow_add]
    ring
  have hEt : E55 s≤s.t := Nat.sub_le _ _
  have hp := s.pmin
  have hp2 : 8*s.p≤s.p^2 := by nlinarith
  rw [hpow]
  omega

theorem weightedBounds56 (s : Input55) (ht : s.t<2*s.p) (hq : 3^s.t<s.q) :
    (e56 s:ℝ)*Real.log 2≤(12*(s.b:ℝ))*Real.log s.p ∧
    (E55 s:ℝ)*Real.log 3≤(12*(s.b:ℝ))*Real.log s.p ∧
    (M56 s:ℝ)*Real.log s.p≤(12*(s.b:ℝ))*Real.log s.p := by
  have hp := pReal56 s
  have hpl := Real.log_pos (by linarith : (1:ℝ)<s.p)
  have hb : (1:ℝ)≤s.b := by exact_mod_cast (show 1≤s.b by have := s.bpos;omega)
  have hu : (s.u:ℝ)≤7 := by exact_mod_cast (uBounds56 s).2
  have hap : (2:ℝ)^s.a≤(s.p:ℝ)^2 := by exact_mod_cast aPowBound56 s ht
  have hal := Real.log_le_log (show (0:ℝ)<2^s.a by positivity) hap
  simp only [Real.log_pow,Nat.cast_ofNat] at hal
  have hX : Real.log (X56 s)≤((s.b:ℝ)+2)*Real.log s.p := by rw [logX56];linarith
  have hqX : (s.q:ℝ)≤X56 s := by
    have h := s.eqLeft
    have H : X56 s+1=3*(s.q:ℝ) := by unfold X56;exact_mod_cast h
    have hXpos := XPos56 s
    have hq11 : (1:ℝ)≤s.q := by exact_mod_cast (show 1≤s.q by exact s.hq.pos)
    linarith
  have htE : E55 s≤s.t := Nat.sub_le _ _
  have h3 : (3:ℝ)^E55 s≤X56 s := by
    have H : (3:ℝ)^s.t<(s.q:ℝ) := by exact_mod_cast hq
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) htE).trans (H.le.trans hqX)
  have hT := Real.log_le_log (show (0:ℝ)<3^E55 s by positivity) h3
  rw [Real.log_pow] at hT
  have hM : (M56 s:ℝ)≤7*(s.b:ℝ) := by
    have H : M56 s≤s.b*s.u := Nat.sub_le _ _
    have H' : (M56 s:ℝ)≤(s.b:ℝ)*(s.u:ℝ) := by exact_mod_cast H
    exact H'.trans (by nlinarith)
  have hMp := mul_le_mul_of_nonneg_right hM hpl.le
  have hL : L56 s≤1 := by
    have H := LUpper56 s
    have hx := Xlarge56 s
    have HX : (7:ℝ)≤X56 s := by linarith
    have hq : (7:ℝ)/X56 s≤1 := (div_le_one (XPos56 s)).mpr HX
    exact H.le.trans hq
  have hpl1 : 1<Real.log s.p := by
    apply (Real.lt_log_iff_exp_lt (by linarith : (0:ℝ)<s.p)).mpr
    linarith [Real.exp_one_lt_d9]
  have hL' := hL.trans hpl1.le
  have hlinear := weightedLinear56 s
  have hbs : 0≤(s.b:ℝ)*Real.log s.p := by positivity
  have hmul := mul_le_mul_of_nonneg_right hb hpl.le
  refine ⟨?_,?_,?_⟩ <;> nlinarith [hT,hX,hMp,hL',hlinear,hmul]

/-- Precisely the weighted three-logarithm specialization of Matveev's
    theorem over Q used in the archived analytic argument. This is a
    proposition to be supplied by the external theorem, NOT a new Lean axiom. -/
def WeightedMatveevThree56 : Prop :=
  ∀ (p e T M B : Nat), p.Prime → 3<p → 0<M → 1≤B →
    (e:ℝ)*Real.log 2≤(B:ℝ)*Real.log p →
    (T:ℝ)*Real.log 3≤(B:ℝ)*Real.log p →
    (M:ℝ)*Real.log p≤(B:ℝ)*Real.log p →
    let L := (e:ℝ)*Real.log 2-(T:ℝ)*Real.log 3-(M:ℝ)*Real.log p
    0<L → -(matveevK56*Real.log p*Real.log (3*Real.exp 1/2*(B:ℝ)))<Real.log L

theorem matveevLowerFromWeights56 (s : Input55) (ht : s.t<2*s.p) (hq : 3^s.t<s.q)
    (hMatveev : WeightedMatveevThree56) :
    -(matveevK56*Real.log s.p*Real.log (18*Real.exp 1*(s.b:ℝ)))<Real.log (L56 s) := by
  obtain ⟨he,hT,hM⟩ := weightedBounds56 s ht hq
  have h := hMatveev s.p (e56 s) (E55 s) (M56 s) (12*s.b)
      s.hp (by have := s.pmin;omega) (MPos56 s) (by have := s.bpos;omega)
      (by exact_mod_cast he) (by exact_mod_cast hT) (by exact_mod_cast hM)
      (by rw [←weightedLinear56];exact LPositive56 s)
  have heq : 3*Real.exp 1/2*((12*s.b:Nat):ℝ)=18*Real.exp 1*(s.b:ℝ) := by push_cast;ring
  rwa [heq,←weightedLinear56] at h

theorem arithmeticClosureWeighted56 (s : Input55) (hc : FiniteChecks56)
    (ht : s.t<2*s.p) (hq : 3^s.t<s.q) (hMatveev : WeightedMatveevThree56) : False :=
  arithmeticClosureFromMatveev56 s hc (matveevLowerFromWeights56 s ht hq hMatveev)
end Stage56
#print axioms Stage56.weightedLinear56
#print axioms Stage56.weightedBounds56
#print axioms Stage56.matveevLowerFromWeights56
#print axioms Stage56.arithmeticClosureWeighted56
