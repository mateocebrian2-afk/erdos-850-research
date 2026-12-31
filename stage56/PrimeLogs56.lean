import Weighted56
import Mathlib.Data.Nat.Factorization.Basic
namespace Stage56
set_option maxHeartbeats 0

theorem logNaturalProduct56 (p i j k : Nat) (hp : 0<p) :
    Real.log ((2^i*3^j*p^k:Nat):ℝ)=
      (i:ℝ)*Real.log 2+(j:ℝ)*Real.log 3+(k:ℝ)*Real.log p := by
  push_cast
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  simp only [Real.log_mul (show (2:ℝ)^i*(3:ℝ)^j≠0 by positivity) (show (p:ℝ)^k≠0 by positivity),
    Real.log_mul (show (2:ℝ)^i≠0 by positivity) (show (3:ℝ)^j≠0 by positivity),Real.log_pow]

theorem intNatDiff56 (z : Int) :
    (z:ℝ)=(z.toNat:ℝ)-((-z).toNat:ℝ) := by
  have H : z=(z.toNat:Int)-((-z).toNat:Int) := by omega
  exact_mod_cast H

/-- Linear independence over Z of the three real logarithms, by the
    unique prime factorization of the products of positive powers. -/
theorem primeLogsIndependent56 (p : Nat) (hp : p.Prime) (hp3 : 3<p)
    (x y z : Int) (h : (x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3+(z:ℝ)*Real.log p=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  let U := 2^x.toNat*3^y.toNat*p^z.toNat
  let V := 2^(-x).toNat*3^(-y).toNat*p^(-z).toNat
  have hU : 0<U := by unfold U;positivity
  have hV : 0<V := by unfold V;positivity
  have hlogs : Real.log (U:ℝ)=Real.log (V:ℝ) := by
    unfold U V
    rw [logNaturalProduct56 p _ _ _ hp.pos,logNaturalProduct56 p _ _ _ hp.pos]
    rw [intNatDiff56 x,intNatDiff56 y,intNatDiff56 z] at h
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
end Stage56
#print axioms Stage56.primeLogsIndependent56
