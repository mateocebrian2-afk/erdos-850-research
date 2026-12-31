import Vand39
import Pair38
namespace Erdos850.N41
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000
open Cubic850.N38 Quintic850.N39

theorem chooseTailPrime {p : ℕ} (hp : 0<p) (n k : ℕ) (e : ℚ) :
    Ring.choose ((n:ℚ)+e/(p:ℚ)) k = tailBlock p e n k / ((p:ℚ)^k*(k.factorial:ℚ)) := by
  have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  rw [Ring.choose_eq_smul,smul_eq_mul,← Polynomial.aeval_eq_smeval,aeval_def,
    eval₂_eq_eval_map,descPochhammer_map,descPochhammer_eval_eq_prod_range]
  have E : tailBlock p e n k =
      (p:ℚ)^k * ∏ i ∈ range k, ((n:ℚ)+e/(p:ℚ)-i) := by
    unfold tailBlock
    calc
      _ = ∏ i ∈ range k, (p:ℚ)*((n:ℚ)+e/(p:ℚ)-i) := by
        apply prod_congr rfl
        intro i hi
        field_simp <;> ring
      _ = _ := by rw [prod_mul_distrib,prod_const,card_range]
  rw [E]
  field_simp

theorem padeA_asPrimeU {p : ℕ} (hp : 0<p) (n : ℕ) : padeA p n = UPoly ((n:ℚ)+1/(p:ℚ)) ((n:ℚ)-1/(p:ℚ)) n := by
  unfold padeA UPoly
  apply sum_congr rfl
  intro j hj
  rw [show (n:ℚ)-1/(p:ℚ)=(n:ℚ)+(-1)/(p:ℚ) by ring,chooseTailPrime hp,chooseTailPrime hp]
  have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  unfold aCoeff scale
  have H : j+(n-j)=n := by have := mem_range.mp hj;omega
  congr 1
  congr 1
  have P : (p:ℚ)^n=(p:ℚ)^j*(p:ℚ)^(n-j) := by rw [←pow_add,H]
  rw [P]
  field_simp

theorem padeB_asPrimeU {p : ℕ} (hp : 0<p) (n : ℕ) : padeB p n = UPoly ((n:ℚ)-1/(p:ℚ)) ((n:ℚ)+1/(p:ℚ)) n := by
  unfold padeB UPoly
  apply sum_congr rfl
  intro j hj
  rw [show (n:ℚ)-1/(p:ℚ)=(n:ℚ)+(-1)/(p:ℚ) by ring,chooseTailPrime hp,chooseTailPrime hp]
  have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  unfold bCoeff scale
  have H : j+(n-j)=n := by have := mem_range.mp hj;omega
  congr 1
  congr 1
  have P : (p:ℚ)^n=(p:ℚ)^j*(p:ℚ)^(n-j) := by rw [←pow_add,H]
  rw [P]
  field_simp

end
end Erdos850.N41
#print axioms Erdos850.N41.chooseTailPrime
#print axioms Erdos850.N41.padeA_asPrimeU
#print axioms Erdos850.N41.padeB_asPrimeU
