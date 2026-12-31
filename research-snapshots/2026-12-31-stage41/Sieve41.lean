import Odd38
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Erdos850.N41
open Cubic850.N38
set_option maxHeartbeats 1500000

theorem inverseRootUnique {m r v Y R : ℕ} (hm : Odd m) (hY : Odd Y) (hR : Odd R)
    (hy : 3^r*Y^m ≡ 1 [MOD 2^v]) (hr : 3^r*R^m ≡ 1 [MOD 2^v]) :
    Y ≡ R [MOD 2^v] := by
  have hc : Nat.Coprime (2^v) (3^r) := (show Nat.Coprime 2 3 by decide).pow v r
  have he := Nat.ModEq.cancel_left_of_coprime hc (hr.trans hy.symm)
  have he' : (2:ℤ)^v ∣ (Y:ℤ)^m-(R:ℤ)^m := by
    exact_mod_cast he.dvd
  have hY' : Odd (Y:ℤ) := by exact_mod_cast hY
  have hR' : Odd (R:ℤ) := by exact_mod_cast hR
  have hd := oddPowerCancel hm hR' hY' he'
  apply Nat.ModEq.symm
  apply Nat.modEq_iff_dvd.mpr
  exact_mod_cast hd

/-- A single verified residue excludes an entire interval of precision.
    The certificate is finite; the implication is uniform in all parameters. -/
theorem excludeInterval {m r v c U A B h Y R : ℕ}
    (hm : Odd m) (hY : Odd Y) (hR : Odd R) (hv : v≤c) (hc : c≤U)
    (hsmall : R<2^v) (hbig : 2^h≤R) (hgap : A*U<B*h)
    (hroot : 3^r*R^m ≡ 1 [MOD 2^v]) (hsol : 3^r*Y^m ≡ 1 [MOD 2^c])
    (height : Y^B≤2^(A*c)) : False := by
  have H := inverseRootUnique hm hY hR (hsol.of_dvd (pow_dvd_pow _ hv)) hroot
  have HR : Y%2^v=R := (show Y%2^v=R%2^v from H).trans (Nat.mod_eq_of_lt hsmall)
  have HY : R≤Y := by rw [←HR]; exact Nat.mod_le _ _
  have E := Nat.pow_le_pow_left (hbig.trans HY) B
  rw [←pow_mul,mul_comm h B] at E
  have HH : A*c<B*h := (Nat.mul_le_mul_left A hc).trans_lt hgap
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) HH)) (E.trans height)

/-- The prior logarithmic height implies the exact integer test. -/
theorem heightInt {Y A B c : ℕ} (hY : 0<Y)
    (H : (B:ℝ)*Real.log Y≤(A:ℝ)*(c:ℝ)*Real.log 2) :
    Y^B≤2^(A*c) := by
  have h1 : (0:ℝ)<Y := by exact_mod_cast hY
  have h2 : (0:ℝ)<(2:ℝ)^(A*c) := by positivity
  have hh : Real.log ((Y:ℝ)^B)≤Real.log ((2:ℝ)^(A*c)) := by
    rw [Real.log_pow,Real.log_pow,Nat.cast_mul]
    exact H
  exact_mod_cast (Real.strictMonoOn_log.le_iff_le (show (Y:ℝ)^B∈Set.Ioi 0 from pow_pos h1 B)
     h2).mp hh

/-- Newton doubling for an odd inverse root of 3^r. The certificates below
    independently check the final congruence, so no correctness assumption
    about this algorithm is needed. -/
def inverseRoot (m r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
      let M := 2^(2^(k+1))
      let x := inverseRoot m r k
      let j := ((List.range m).find? fun j => (j*M+1)%m==0).getD 0
      let inv := (j*M+1)/m
      let f := (3^r*x^m-1)%M
      (x*(1+M-(f*inv)%M))%M

def rootCert (m r k : ℕ) : Prop :=
  let v := 2^k
  let R := inverseRoot m r k
  R%2=1 ∧ R<2^v ∧ 2^(v-64)≤R ∧ 3^r*R^m ≡ 1 [MOD 2^v]

instance (m r k : ℕ) : Decidable (rootCert m r k) := by
  unfold rootCert
  infer_instance

end Erdos850.N41
#print axioms Erdos850.N41.excludeInterval
#print axioms Erdos850.N41.heightInt
