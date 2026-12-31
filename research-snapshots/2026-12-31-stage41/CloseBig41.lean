import Reduction41
import CertBig41
namespace Erdos850.N41
set_option maxHeartbeats 1000000

/-- Finite exclusion for the original descending congruence and the coupled
    real height, without assuming the reduced Y congruence or its height. -/
theorem descendingQuinticBig {q t c b : ℕ} (hq : Odd q)
    (ht : Nat.Coprime t 5) (hb : 1002≤b) (hcb : 26*b*5<c)
    (hc1 : c≤268435456) (hT : (t:ℝ)*Real.log 3≤Real.log q)
    (hH : 5*Real.log q+((t:ℝ)+5)/2*Real.log 3≤(c:ℝ)*Real.log 2)
    (hmod : 3^t*q^5 ≡ 1 [MOD 2^c]) : False := by
  obtain ⟨hr,hr',hY,hsol⟩ := inverseRelation (by decide : 2≤5) ht hq hmod
  have hc0 : 65536≤c := by omega
  have hq0 : 0<q := by obtain ⟨j,hj⟩ := hq; omega
  exact quinticSieveBig hr (by omega) hc0 hc1 hY hsol (quinticReducedHeight hq0 hT hH)

theorem descendingSepticBig {q t c b : ℕ} (hq : Odd q)
    (ht : Nat.Coprime t 7) (hb : 1002≤b) (hcb : 26*b*7<c)
    (hc1 : c≤402653184) (hT : (t:ℝ)*Real.log 3≤Real.log q)
    (hH : 7*Real.log q+((t:ℝ)+7)/2*Real.log 3≤(c:ℝ)*Real.log 2)
    (hmod : 3^t*q^7 ≡ 1 [MOD 2^c]) : False := by
  obtain ⟨hr,hr',hY,hsol⟩ := inverseRelation (by decide : 2≤7) ht hq hmod
  have hc0 : 65536≤c := by omega
  have hq0 : 0<q := by obtain ⟨j,hj⟩ := hq; omega
  exact septicSieveBig hr (by omega) hc0 hc1 hY hsol (septicReducedHeight hq0 hT hH)

end Erdos850.N41
#print axioms Erdos850.N41.descendingQuinticBig
#print axioms Erdos850.N41.descendingSepticBig
