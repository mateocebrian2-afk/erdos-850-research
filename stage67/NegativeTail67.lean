import BinomialTail66
import Mathlib.Tactic
namespace Stage67
open Stage66 Finset
set_option maxHeartbeats 0

def negTail67 (u k : Nat) (x : Int) : Int :=
  ∑ j ∈ range k, (-1:Int)^j*(Nat.choose (u+j-1) j:Int)*x^j

theorem fullInverse67 (u : Nat) (x : Int) (hu : u=3 ∨ u=5 ∨ u=7) :
    ∃ R : Int, (1+x)^u*negTail67 u 30 x=1+x^30*R := by
  rcases hu with rfl|rfl|rfl
  · refine ⟨(-496:Int)*x^0 + (-960:Int)*x^1 + (-465:Int)*x^2,?_⟩
    norm_num [negTail67,Finset.sum_range_succ,Nat.choose]
    ring
  · refine ⟨(-46376:Int)*x^0 + (-179520:Int)*x^1 + (-260865:Int)*x^2 + (-168640:Int)*x^3 + (-40920:Int)*x^4,?_⟩
    norm_num [negTail67,Finset.sum_range_succ,Nat.choose]
    ring
  · refine ⟨(-1947792:Int)*x^0 + (-11309760:Int)*x^1 + (-27390825:Int)*x^2 + (-35414400:Int)*x^3 + (-25779600:Int)*x^4 + (-10017216:Int)*x^5 + (-1623160:Int)*x^6,?_⟩
    norm_num [negTail67,Finset.sum_range_succ,Nat.choose]
    ring

/-- The omitted terms of the finite inverse polynomial are divisible by x^k. -/
theorem inverseTailDvd67 (u k : Nat) (x : Int) (hk : k≤30) :
    x^k∣negTail67 u 30 x-negTail67 u k x := by
  unfold negTail67
  rw [show 30=k+(30-k) by omega,Finset.sum_range_add,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  rw [pow_add x]
  exact ⟨(-1:Int)^(k+j)*(Nat.choose (u+(k+j)-1) (k+j):Int)*x^j,by ring⟩

theorem inverseIdentity67 (u k : Nat) (x : Int) (hu : u=3∨u=5∨u=7) (hk : k≤30) :
    x^k∣(1+x)^u*negTail67 u k x-1 := by
  obtain ⟨R,H⟩ := fullInverse67 u x hu
  obtain ⟨W,HW⟩ := inverseTailDvd67 u k x hk
  have he : x^30=x^k*x^(30-k) := by rw [←pow_add,Nat.add_sub_cancel' hk]
  refine ⟨x^(30-k)*R-(1+x)^u*W,?_⟩
  have H' : (1+x)^u*negTail67 u 30 x=1+x^k*x^(30-k)*R := by rwa [he] at H
  have HW' : negTail67 u 30 x=negTail67 u k x+x^k*W := by linarith only [HW]
  rw [HW',mul_add] at H'
  linear_combination H'

theorem recoverNegative67 (P U C : Int) (u k : Nat) (hu : u=3∨u=5∨u=7) (hk : k≤30)
    (h : P^k∣C*(1+P*U)^u-1) :
    P^k∣C-negTail67 u k (P*U) := by
  obtain ⟨T,HT⟩ := inverseIdentity67 u k (P*U) hu hk
  obtain ⟨W,HW⟩ := h
  rw [mul_pow] at HT
  refine ⟨negTail67 u k (P*U)*W-C*U^k*T,?_⟩
  linear_combination (negTail67 u k (P*U))*HW-C*HT

theorem coefBound67 (u j : Nat) (hu : u=3∨u=5∨u=7) (hj : j<30) :
    2*Nat.choose (u+j-1) j<970000000000000 := by
  have hu0 : 1≤u := by rcases hu with h|h|h <;> omega
  have hu7 : u≤7 := by rcases hu with h|h|h <;> omega
  have H := Nat.choose_symm (show j≤u+j-1 by omega)
  rw [show u+j-1-j=u-1 by omega] at H
  have H0 : Nat.choose (u+j-1) j=Nat.choose (u+j-1) (u-1) := H.symm
  rw [H0]
  have H1 := Nat.choose_le_pow (u+j-1) (u-1)
  have H2 : (u+j-1)^(u-1)≤36^6 :=
    (Nat.pow_le_pow_left (by omega : u+j-1≤36) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Nat.mul_le_mul_left 2 (H1.trans H2)).trans_lt (by decide)

#print axioms Stage67.fullInverse67
#print axioms Stage67.inverseIdentity67
#print axioms Stage67.recoverNegative67
end Stage67
