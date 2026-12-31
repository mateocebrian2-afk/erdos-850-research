import Vand39
import Pair38
namespace Quintic850.N39
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000
open Cubic850.N38

theorem chooseTail (n k : ℕ) (e : ℚ) :
    Ring.choose ((n:ℚ)+e/5) k = tailBlock 5 e n k / ((5:ℚ)^k*(k.factorial:ℚ)) := by
  rw [Ring.choose_eq_smul,smul_eq_mul,← Polynomial.aeval_eq_smeval,aeval_def,
    eval₂_eq_eval_map,descPochhammer_map,descPochhammer_eval_eq_prod_range]
  have E : tailBlock 5 e n k =
      (5:ℚ)^k * ∏ i ∈ range k, ((n:ℚ)+e/5-i) := by
    unfold tailBlock
    simp only [Nat.cast_ofNat]
    calc
      _ = ∏ i ∈ range k, 5*((n:ℚ)+e/5-i) := by
        apply prod_congr rfl
        intro i hi
        ring
      _ = _ := by rw [prod_mul_distrib,prod_const,card_range]
  rw [E]
  field_simp

theorem padeA_asU (n : ℕ) : padeA 5 n = UPoly ((n:ℚ)+1/5) ((n:ℚ)-1/5) n := by
  unfold padeA UPoly
  apply sum_congr rfl
  intro j hj
  rw [show (n:ℚ)-1/5=(n:ℚ)+(-1)/5 by ring,chooseTail,chooseTail]
  unfold aCoeff scale
  have H : j+(n-j)=n := by have := mem_range.mp hj;omega
  congr 1
  congr 1
  have P : (5:ℚ)^n=5^j*5^(n-j) := by rw [←pow_add,H]
  simp only [Nat.cast_ofNat,P]
  field_simp

theorem padeB_asU (n : ℕ) : padeB 5 n = UPoly ((n:ℚ)-1/5) ((n:ℚ)+1/5) n := by
  unfold padeB UPoly
  apply sum_congr rfl
  intro j hj
  rw [show (n:ℚ)-1/5=(n:ℚ)+(-1)/5 by ring,chooseTail,chooseTail]
  unfold bCoeff scale
  have H : j+(n-j)=n := by have := mem_range.mp hj;omega
  congr 1
  congr 1
  have P : (5:ℚ)^n=5^j*5^(n-j) := by rw [←pow_add,H]
  simp only [Nat.cast_ofNat,P]
  field_simp

end
end Quintic850.N39
#print axioms Quintic850.N39.chooseTail
#print axioms Quintic850.N39.padeA_asU
#print axioms Quintic850.N39.padeB_asU
