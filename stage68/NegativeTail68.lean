import BinomialTail66
import Mathlib.Tactic
namespace Stage68
open Stage66 Finset
set_option maxHeartbeats 0

def negTail68 (u k : Nat) (x : Int) : Int :=
  ∑ j ∈ range k, (-1:Int)^j*(Nat.choose (u+j-1) j:Int)*x^j

theorem fullInverse68 (u : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    ∃ R : Int, (1+x)^u*negTail68 u 40 x=1+x^40*R := by
  have H : u=3∨u=5∨u=7∨u=9∨u=11∨u=13∨u=15 := by
    obtain ⟨hl,hh,ho⟩ := hu
    rcases ho with ⟨r,hr⟩
    omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨(-861:Int)*x^0 + (-1680:Int)*x^1 + (-820:Int)*x^2,?_⟩
    norm_num [negTail68,Finset.sum_range_succ,Nat.choose]
    ring
  · refine ⟨(-135751:Int)*x^0 + (-529760:Int)*x^1 + (-775720:Int)*x^2 + (-505120:Int)*x^3 + (-123410:Int)*x^4,?_⟩
    norm_num [negTail68,Finset.sum_range_succ,Nat.choose]
    ring
  · refine ⟨(-9366819:Int)*x^0 + (-54830160:Int)*x^1 + (-133811700:Int)*x^2 + (-174266400:Int)*x^3 + (-127729350:Int)*x^4 + (-49956368:Int)*x^5 + (-8145060:Int)*x^6,?_⟩
    norm_num [negTail68,Finset.sum_range_succ,Nat.choose]
    ring
  · refine ⟨(-377348994:Int)*x^0 + (-2945162880:Int)*x^1 + (-10062639840:Int)*x^2 + (-19657249920:Int)*x^3 + (-24013117800:Int)*x^4 + (-18783594368:Int)*x^5 + (-9187627680:Int)*x^6 + (-2569184640:Int)*x^7 + (-314457495:Int)*x^8,?_⟩
    norm_num [negTail68,Finset.sum_range_succ,Nat.choose]
    ring
  · refine ⟨(-10272278170:Int)*x^0 + (-100217348000:Int)*x^1 + (-440240493000:Int)*x^2 + (-1146672912000:Int)*x^3 + (-1961071287000:Int)*x^4 + (-2300990310080:Int)*x^5 + (-1875807318000:Int)*x^6 + (-1049083728000:Int)*x^7 + (-385210431375:Int)*x^8 + (-83855332000:Int)*x^9 + (-8217822536:Int)*x^10,?_⟩
    norm_num [negTail68,Finset.sum_range_succ,Nat.choose]
    ring
  · refine ⟨(-206379406870:Int)*x^0 + (-2416149153600:Int)*x^1 + (-12972419860400:Int)*x^2 + (-42235785592000:Int)*x^3 + (-92870733091500:Int)*x^4 + (-145291102436480:Int)*x^5 + (-165821366911200:Int)*x^6 + (-139108502332800:Int)*x^7 + (-85131505333875:Int)*x^8 + (-37064056744000:Int)*x^9 + (-10896832682736:Int)*x^10 + (-1942394417600:Int)*x^11 + (-158753389900:Int)*x^12,?_⟩
    norm_num [negTail68,Finset.sum_range_succ,Nat.choose]
    ring
  · refine ⟨(-3245372870670:Int)*x^0 + (-44327044087200:Int)*x^1 + (-281265648791400:Int)*x^2 + (-1098898348766400:Int)*x^3 + (-2953289312309700:Int)*x^4 + (-5775321321850080:Int)*x^5 + (-8474656287497400:Int)*x^6 + (-9479250801820800:Int)*x^7 + (-8121545608851675:Int)*x^8 + (-5303866520066400:Int)*x^9 + (-2598894594832536:Int)*x^10 + (-926522137195200:Int)*x^11 + (-227176100946900:Int)*x^12 + (-34290732218400:Int)*x^13 + (-2403979904200:Int)*x^14,?_⟩
    norm_num [negTail68,Finset.sum_range_succ,Nat.choose]
    ring

/-- The omitted terms of the finite inverse polynomial are divisible by x^k. -/
theorem inverseTailDvd68 (u k : Nat) (x : Int) (hk : k≤40) :
    x^k∣negTail68 u 40 x-negTail68 u k x := by
  unfold negTail68
  rw [show 40=k+(40-k) by omega,Finset.sum_range_add,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  rw [pow_add x]
  exact ⟨(-1:Int)^(k+j)*(Nat.choose (u+(k+j)-1) (k+j):Int)*x^j,by ring⟩

theorem inverseIdentity68 (u k : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : k≤40) :
    x^k∣(1+x)^u*negTail68 u k x-1 := by
  obtain ⟨R,H⟩ := fullInverse68 u x hu
  obtain ⟨W,HW⟩ := inverseTailDvd68 u k x hk
  have he : x^40=x^k*x^(40-k) := by rw [←pow_add,Nat.add_sub_cancel' hk]
  refine ⟨x^(40-k)*R-(1+x)^u*W,?_⟩
  have H' : (1+x)^u*negTail68 u 40 x=1+x^k*x^(40-k)*R := by rwa [he] at H
  have HW' : negTail68 u 40 x=negTail68 u k x+x^k*W := by linarith only [HW]
  rw [HW',mul_add] at H'
  linear_combination H'

theorem recoverNegative68 (P U C : Int) (u k : Nat) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : k≤40)
    (h : P^k∣C*(1+P*U)^u-1) :
    P^k∣C-negTail68 u k (P*U) := by
  obtain ⟨T,HT⟩ := inverseIdentity68 u k (P*U) hu hk
  obtain ⟨W,HW⟩ := h
  rw [mul_pow] at HT
  refine ⟨negTail68 u k (P*U)*W-C*U^k*T,?_⟩
  linear_combination (negTail68 u k (P*U))*HW-C*HT

theorem coefBound68 (u j : Nat) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hj : j<40) :
    2*Nat.choose (u+j-1) j<970000000000000 := by
  have H : u<16 := by have := hu.2.1; omega
  have Htab : ∀ (v : Fin 16) (w : Fin 40), 2*Nat.choose (v.val+w.val-1) w.val<970000000000000 := by
    decide
  exact Htab ⟨u,H⟩ ⟨j,hj⟩

#print axioms Stage68.fullInverse68
#print axioms Stage68.inverseIdentity68
#print axioms Stage68.recoverNegative68
end Stage68
