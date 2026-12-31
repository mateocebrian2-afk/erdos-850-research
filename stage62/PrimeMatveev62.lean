import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
namespace Stage62
set_option maxHeartbeats 0

noncomputable def matveevC62 : ℝ := (16/6)*Real.exp 1^3*9*5*16^4*(3*Real.exp 1/2)
noncomputable def matveevC062 : ℝ := 101/5+(11/2)*Real.log 3
noncomputable def matveevK62 : ℝ := matveevC62*matveevC062*Real.log 2*Real.log 3

theorem logThreeUpper62 : Real.log 3 < 11/10 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have H := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤11/10 by norm_num) 6
  apply lt_of_lt_of_le _ H
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem matveevKPos62 : 0<matveevK62 := by
  unfold matveevK62 matveevC62 matveevC062
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  positivity

theorem matveevKUpper62 : matveevK62<13100000000 := by
  have he : Real.exp 1≤272/100 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.log 2≤347/500 := by linarith [Real.log_two_lt_d9]
  have h3 : Real.log 3≤11/10 := logThreeUpper62.le
  have hp : Real.exp 1^3≤(272/100:ℝ)^3 := pow_le_pow_left₀ (Real.exp_pos _).le he _
  have hC : matveevC62≤(16/6)*(272/100:ℝ)^3*9*5*16^4*(3*(272/100)/2) := by
    unfold matveevC62
    gcongr
  have hC0 : matveevC062≤101/5+(11/2)*(11/10:ℝ) := by unfold matveevC062; linarith
  have hK : matveevK62≤((16/6)*(272/100:ℝ)^3*9*5*16^4*(3*(272/100)/2))*
        (101/5+(11/2)*(11/10))*(347/500)*(11/10) := by
    unfold matveevK62
    have hc : 0<matveevC62 := by unfold matveevC62;positivity
    have hc0 : 0<matveevC062 := by
      unfold matveevC062
      have := Real.log_pos (by norm_num : (1:ℝ)<3)
      positivity
    have hp2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hp3 := Real.log_pos (by norm_num : (1:ℝ)<3)
    gcongr
  exact lt_of_le_of_lt hK (by norm_num)


theorem logNaturalProduct62 (p i j k : Nat) (hp : 0<p) :
    Real.log ((2^i*3^j*p^k:Nat):ℝ)=
      (i:ℝ)*Real.log 2+(j:ℝ)*Real.log 3+(k:ℝ)*Real.log p := by
  push_cast
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  simp only [Real.log_mul (show (2:ℝ)^i*(3:ℝ)^j≠0 by positivity) (show (p:ℝ)^k≠0 by positivity),
    Real.log_mul (show (2:ℝ)^i≠0 by positivity) (show (3:ℝ)^j≠0 by positivity),Real.log_pow]

theorem intNatDiff62 (z : Int) :
    (z:ℝ)=(z.toNat:ℝ)-((-z).toNat:ℝ) := by
  have H : z=(z.toNat:Int)-((-z).toNat:Int) := by omega
  exact_mod_cast H

/-- Linear independence over Z of the three real logarithms, by the
    unique prime factorization of the products of positive powers. -/
theorem primeLogsIndependent62 (p : Nat) (hp : p.Prime) (hp3 : 3<p)
    (x y z : Int) (h : (x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3+(z:ℝ)*Real.log p=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  let U := 2^x.toNat*3^y.toNat*p^z.toNat
  let V := 2^(-x).toNat*3^(-y).toNat*p^(-z).toNat
  have hU : 0<U := by unfold U;positivity
  have hV : 0<V := by unfold V;positivity
  have hlogs : Real.log (U:ℝ)=Real.log (V:ℝ) := by
    unfold U V
    rw [logNaturalProduct62 p _ _ _ hp.pos,logNaturalProduct62 p _ _ _ hp.pos]
    rw [intNatDiff62 x,intNatDiff62 y,intNatDiff62 z] at h
    linarith
  have heq : U=V := by
    have H := Real.log_injOn_pos (show (U:ℝ)∈Set.Ioi 0 from Set.mem_Ioi.mpr (by exact_mod_cast hU))
      (show (V:ℝ)∈Set.Ioi 0 from Set.mem_Ioi.mpr (by exact_mod_cast hV)) hlogs
    exact_mod_cast H
  have hF := congrArg Nat.factorization heq
  unfold U V at hF
  simp only [Nat.factorization_mul (show 2^x.toNat*3^y.toNat≠0 by positivity)
      (show p^z.toNat≠0 by positivity),
    Nat.factorization_mul (show 2^(-x).toNat*3^(-y).toNat≠0 by positivity)
      (show p^(-z).toNat≠0 by positivity),
    Nat.factorization_mul (show 2^x.toNat≠0 by positivity) (show 3^y.toNat≠0 by positivity),
    Nat.factorization_mul (show 2^(-x).toNat≠0 by positivity) (show 3^(-y).toNat≠0 by positivity),
    Nat.Prime.factorization_pow Nat.prime_two,Nat.Prime.factorization_pow Nat.prime_three,Nat.Prime.factorization_pow hp] at hF
  have h2 := congrArg (fun F : Nat →₀ Nat => F 2) hF
  have h3 := congrArg (fun F : Nat →₀ Nat => F 3) hF
  have hP := congrArg (fun F : Nat →₀ Nat => F p) hF
  have hp2 : p≠2 := by omega
  have hp3' : p≠3 := by omega
  simp [Finsupp.add_apply,Finsupp.single_apply,hp2,hp3',Ne.symm hp2,Ne.symm hp3'] at h2 h3 hP
  omega

/-- External Matveev (2000), Theorem 2.1, for three positive integer
    logarithms over Q, using the weighted parameter. Stated explicitly
    as a Proposition to be supplied from that published theorem.
    We deliberately do not introduce an axiom or prove Matveev's theorem. -/
def MatveevQThree62 : Prop :=
  ∀ (n1 n2 n3 : Nat) (x y z : Int) (B : Nat),
    1<n1 → 1<n2 → 1<n3 → z≠0 → 1≤B →
    (∀ i j k : Int, (i:ℝ)*Real.log n1+(j:ℝ)*Real.log n2+(k:ℝ)*Real.log n3=0 →
      i=0 ∧ j=0 ∧ k=0) →
    |(x:ℝ)| * Real.log n1≤(B:ℝ)*Real.log n3 →
    |(y:ℝ)| * Real.log n2≤(B:ℝ)*Real.log n3 →
    |(z:ℝ)| * Real.log n3≤(B:ℝ)*Real.log n3 →
    let L := (x:ℝ)*Real.log n1+(y:ℝ)*Real.log n2+(z:ℝ)*Real.log n3;
    -(matveevC62*matveevC062*Real.log (3*Real.exp 1/2*(B:ℝ))*
      Real.log n1*Real.log n2*Real.log n3)<Real.log (abs L)


theorem inverseMatveev62 (hm : MatveevQThree62) (p e T M : Nat)
    (hp : p.Prime) (hp3 : 3<p) (hM : 0<M)
    (he : (e:ℝ)*Real.log 2≤(M:ℝ)*Real.log p)
    (ht : (T:ℝ)*Real.log 3≤(M:ℝ)*Real.log p)
    (hL : 0<(M:ℝ)*Real.log p-(e:ℝ)*Real.log 2-(T:ℝ)*Real.log 3) :
    -(13100000000*Real.log p*Real.log (5*(M:ℝ))) <
      Real.log ((M:ℝ)*Real.log p-(e:ℝ)*Real.log 2-(T:ℝ)*Real.log 3) := by
  have H := hm 2 3 p (-(e:Int)) (-(T:Int)) (M:Int) M (by decide)
    (by decide) (by omega) (by omega) (by omega)
    (by simpa using primeLogsIndependent62 p hp hp3)
    (by simpa using he) (by simpa using ht) (by simp)
  simp only [Int.cast_natCast,Int.cast_neg,Nat.cast_ofNat] at H
  have h_eq : -(e:ℝ)*Real.log 2+ -(T:ℝ)*Real.log 3+(M:ℝ)*Real.log p =
        (M:ℝ)*Real.log p-(e:ℝ)*Real.log 2-(T:ℝ)*Real.log 3 := by ring
  rw [h_eq,abs_of_pos hL] at H
  have hH : -(matveevK62*Real.log p*Real.log (3*Real.exp 1/2*(M:ℝ))) <
      Real.log ((M:ℝ)*Real.log p-(e:ℝ)*Real.log 2-(T:ℝ)*Real.log 3) := by
    convert H using 1
    unfold matveevK62
    ring
  have hMp : (0:ℝ)<M := by exact_mod_cast hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have he5 : 3*Real.exp 1/2<5 := by linarith [Real.exp_one_lt_d9]
  have hloglt : Real.log (3*Real.exp 1/2*(M:ℝ))<Real.log (5*(M:ℝ)) :=
    Real.log_lt_log (by positivity) (mul_lt_mul_of_pos_right he5 hMp)
  have hlogpos : 0<Real.log (3*Real.exp 1/2*(M:ℝ)) := by
    apply Real.log_pos
    have H := Real.exp_one_gt_d9
    nlinarith
  have hprod := (mul_lt_mul_of_pos_right matveevKUpper62 hlogpos).trans
    (mul_lt_mul_of_pos_left hloglt (by norm_num : (0:ℝ)<13100000000))
  have hpl := Real.log_pos (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega))
  have hh := mul_lt_mul_of_pos_right hprod hpl
  nlinarith only [hh,hH]
#print axioms Stage62.primeLogsIndependent62
#print axioms Stage62.inverseMatveev62
end Stage62
