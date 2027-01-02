import Threshold107
import FiveSymbol107
import ExternalFixed107
import LiftsHermite107

/-! A single statement from the no-drop hypothesis, with the reduced step,
three endpoint primes, the private central prime, and the rank-five test. -/
namespace Stage107
open Stage95 Stage98 Stage106
set_option maxHeartbeats 1500000

theorem main107 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1) :
    ∃ t J K : ℕ, 2*(y-x)=t*block95 x ∧ 2<t ∧ reduced107 t J K ∧
      1<J ∧ J∣t ∧ K.Coprime J ∧
      (∃ p r l : ℕ, p.Prime ∧ r.Prime ∧ l.Prime ∧ p≠r ∧ l≠p ∧ l≠r ∧
        p∣y/x ∧ r∣(y+2)/(x+2) ∧ p*r*l∣t+1) ∧
      (∃ q : ℕ, q.Prime ∧ q∣K ∧ ¬q∣t+1) ∧
      (2∣t → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣(y+1)/(x+1) ∧ p*q∣K) ∧
      ∀ i j k m n r s u w z : ℕ,
        (y/x)^i*((y+2)/(x+2))^j*(t+1)^k*K^m*J^n =
        (y/x)^r*((y+2)/(x+2))^s*(t+1)^u*K^w*J^z →
        i=r ∧ j=s ∧ k=u ∧ m=w ∧ n=z := by
  obtain ⟨t,_,_,_,ht,hgt,_⟩ := step106 hx hxy hs hd
  have hr : ∃ J K : ℕ, reduced107 t J K := by
    by_cases h : 2∣t
    · exact ⟨t/2,t/2-1,Or.inl ⟨by omega,by omega⟩⟩
    exact ⟨t,t-2,Or.inr ⟨h,rfl,by omega⟩⟩
  obtain ⟨J,K,hred⟩ := hr
  obtain ⟨hJ,hJt,hcop,hpriv⟩ := privatePrime107 hx hxy hs hd ht hred
  refine ⟨t,J,K,ht,hgt,hred,hJ,hJt,hcop,thirdStepFixed107 hx hxy hs hd ht,hpriv,?_,?_⟩
  · intro he
    rcases hred with ⟨_,_⟩|⟨h,_,_⟩
    · exact multipleCenter107 hx hxy hs ((denominator106 hx hxy).mp hd) ht (by omega) (by omega)
    exact (h he).elim
  intro i j k m n r s u w z h
  exact five107 hx hxy hs hd ht hred h
end Stage107
