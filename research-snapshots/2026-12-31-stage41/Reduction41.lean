import Sieve41
import Height38
namespace Erdos850.N41
open Cubic850.N38 Real
set_option maxHeartbeats 1000000

/-- Convert the original congruence by reducing t modulo the prime exponent.
    No unproved number-theoretic result is used in this conversion. -/
theorem inverseRelation {m t q c : ℕ} (hm : 2≤m) (ht : Nat.Coprime t m)
    (hq : Odd q) (H : 3^t*q^m ≡ 1 [MOD 2^c]) :
    1≤t%m ∧ t%m<m ∧ Odd (3^(t/m)*q) ∧
      3^(t%m)*(3^(t/m)*q)^m ≡ 1 [MOD 2^c] := by
  have hr : t%m≠0 := by
    intro hz
    have h := Nat.dvd_of_mod_eq_zero hz
    have h' : m∣Nat.gcd t m := Nat.dvd_gcd h (dvd_refl _)
    rw [ht.gcd_eq_one] at h'
    exact (by omega : m≠1) (Nat.dvd_one.mp h')
  refine ⟨by omega,Nat.mod_lt _ (by omega), (show Odd (3:ℕ) by decide).pow.mul hq,?_⟩
  have E : 3^(t%m)*(3^(t/m)*q)^m=3^t*q^m := by
    rw [mul_pow,←pow_mul,←mul_assoc,←pow_add,mul_comm (t/m) m,Nat.mod_add_div]
  rwa [E]

theorem reducedLog {m t q : ℕ} (hm : 0<m) (hq : 0<q) :
    Real.log (3^(t/m)*q : ℕ) ≤ Real.log (q:ℝ)+(t:ℝ)*Real.log 3/(m:ℝ) := by
  push_cast
  rw [Real.log_mul (by positivity) (by exact_mod_cast hq.ne'),Real.log_pow]
  have h : (t/m:ℕ)*m≤t := Nat.div_mul_le_self t m
  have h' : ((t/m:ℕ):ℝ)*(m:ℝ)≤t := by exact_mod_cast h
  have h'' : ((t/m:ℕ):ℝ)≤(t:ℝ)/(m:ℝ) :=
    (le_div_iff₀ (by exact_mod_cast hm)).mpr h'
  have H := mul_le_mul_of_nonneg_right h'' (Real.log_nonneg (by norm_num : (1:ℝ)≤3))
  calc
    _ ≤ (t:ℝ)/(m:ℝ)*Real.log 3 + Real.log q := add_le_add_right H _
    _ = _ := by ring

/-- The actual descending quintic height is converted to the integer
    inequality tested by the finite sieve. -/
theorem quinticReducedHeight {t q c : ℕ} (hq : 0<q)
    (ht : (t:ℝ)*Real.log 3≤Real.log q)
    (hc : 5*Real.log q+((t:ℝ)+5)/2*Real.log 3≤(c:ℝ)*Real.log 2) :
    (3^(t/5)*q)^55≤2^(12*c) := by
  have L := reducedLog (m:=5) (t:=t) (by decide) hq
  norm_num at L
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ)≤3)
  have hc' : 5*Real.log q+(t:ℝ)*Real.log 3/2≤(c:ℝ)*Real.log 2 := by linarith
  have H := quinticHeight ht L hc'
  apply heightInt (by positivity : 0<3^(t/5)*q)
  norm_num
  linarith

theorem septicReducedHeight {t q c : ℕ} (hq : 0<q)
    (ht : (t:ℝ)*Real.log 3≤Real.log q)
    (hc : 7*Real.log q+((t:ℝ)+7)/2*Real.log 3≤(c:ℝ)*Real.log 2) :
    (3^(t/7)*q)^105≤2^(16*c) := by
  have L := reducedLog (m:=7) (t:=t) (by decide) hq
  norm_num at L
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ)≤3)
  have hc' : 7*Real.log q+(t:ℝ)*Real.log 3/2≤(c:ℝ)*Real.log 2 := by linarith
  have H := septicHeight ht L hc'
  apply heightInt (by positivity : 0<3^(t/7)*q)
  norm_num
  linarith

end Erdos850.N41
#print axioms Erdos850.N41.inverseRelation
#print axioms Erdos850.N41.quinticReducedHeight
#print axioms Erdos850.N41.septicReducedHeight
