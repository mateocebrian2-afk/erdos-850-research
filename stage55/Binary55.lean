import Arithmetic55
import Logic50
namespace Stage55
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem powCong55 (m x y k : Nat) (h : x%m=y%m) : x^k%m=y^k%m := by
  rw [Nat.pow_mod x,Nat.pow_mod y,h]

theorem powEqOne55 (m x n : Nat) (h : x%m=1%m) : x^n%m=1%m := by
  simpa using powCong55 m x 1 n h

theorem equationLink55 (p q a b c d t u : Nat) (htu : u≤t)
    (hleft : 2^a*p^b+1=3*q) (hright : 2^c*p^d+1=3^t*q^u) :
    3^(t-u)*(2^a*p^b+1)^u=2^c*p^d+1 := by
  rw [hleft,Nat.mul_pow,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel htu,hright]

theorem oddSquare8_55 (p : Nat) (h : p%2=1) : p^2%8=1 := by
  have H := Nat.mod_mod_of_dvd p (by decide : 2∣8)
  rw [h] at H
  have hp := Nat.mod_lt p (by decide : 0<8)
  have hc : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
  rw [Nat.pow_mod p]
  rcases hc with h|h|h|h <;> rw [h] <;> decide

/-- The actual two equations imply the binary congruence, using only
    odd p, even b, the large-c inequality and the elementary link. -/
theorem binaryRule55 (p a b c d E u : Nat)
    (hp : p%2=1) (hb : 2∣b) (hc : a+3≤c)
    (hlink : 3^E*(2^a*p^b+1)^u=2^c*p^d+1) :
    (3^E*(2^a+1)^u)%2^(a+3)=1 := by
  have h8 : p^b%8=1 := by
    rw [Stage50.powerPeriod p 2 b 8 (by decide) (oddSquare8_55 p hp),Nat.mod_eq_zero_of_dvd hb]
    simp
  let m := 2^(a+3)
  have hm : m=2^a*8 := by simp [m,Nat.pow_add]
  have hm1 : 1<m := by rw [hm]; have := Nat.pow_pos (by decide : 0<2) (n:=a); omega
  have hx : (2^a*p^b)%m=2^a%m := by
    rw [hm,Nat.mul_mod_mul_left,h8,Nat.mul_one,Nat.mod_eq_of_lt (by have := Nat.pow_pos (by decide : 0<2) (n:=a); omega : 2^a<2^a*8)]
  have hx' := congrAdd55 m (2^a*p^b) (2^a) 1 hx
  have hpw := powCong55 m (2^a*p^b+1) (2^a+1) u hx'
  have H := congrMul55 m ((2^a*p^b+1)^u) ((2^a+1)^u) (3^E) hpw
  rw [Nat.mul_comm _ (3^E),Nat.mul_comm ((2^a+1)^u) (3^E),hlink] at H
  have hd : m∣2^c*p^d := Nat.dvd_trans (Nat.pow_dvd_pow 2 hc) (Nat.dvd_mul_right _ _)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hm1] at H
  exact H.symm

/-- Direct finite checks of the eight possible normalized exponents. -/
theorem smallBit5u5 : ∀ k : Fin 8, (3^(8*k.val)*33^5)%256=1 → (5*k.val+5)%8=0 := by native_decide
theorem smallBit5u7 : ∀ k : Fin 8, (3^(8*k.val)*33^7)%256=1 → (5*k.val+7)%8=0 := by native_decide
theorem smallBit7u5 : ∀ k : Fin 8, (3^(32*k.val)*129^5)%1024=1 → (5*k.val+5)%8=0 := by native_decide
theorem smallBit7u7 : ∀ k : Fin 8, (3^(32*k.val)*129^7)%1024=1 → (5*k.val+7)%8=0 := by native_decide

theorem smallBitLinear55 (a u E : Nat) (ha : a=5 ∨ a=7) (hu : u=5 ∨ u=7)
    (hE : 2^(a-2)∣E) (hbin : (3^E*(2^a+1)^u)%2^(a+3)=1) :
    ¬2*2^(a-2)∣E ∧ 8*2^(a-2)∣5*E+u*2^(a-2) := by
  obtain ⟨k,hk⟩ := hE
  have hperiod : 3^(2^(a-2)*8)%2^(a+3)=1 := by rcases ha with rfl|rfl <;> native_decide
  have hm : 1<2^(a+3) := by rcases ha with rfl|rfl <;> decide
  have H := Stage50.powerPeriod 3 (2^(a-2)*8) E (2^(a+3)) hm hperiod
  rw [hk,Nat.mul_mod_mul_left] at H
  have H' := congrMul55 (2^(a+3)) (3^(2^(a-2)*k)) (3^(2^(a-2)*(k%8))) ((2^a+1)^u) H
  rw [hk] at hbin
  have hhit := H'.symm.trans hbin
  have h8 : k%8<8 := Nat.mod_lt _ (by decide)
  have hlin : (5*(k%8)+u)%8=0 := by
    rcases ha with rfl|rfl <;> rcases hu with rfl|rfl
    · exact smallBit5u5 ⟨k%8,h8⟩ hhit
    · exact smallBit5u7 ⟨k%8,h8⟩ hhit
    · exact smallBit7u5 ⟨k%8,h8⟩ hhit
    · exact smallBit7u7 ⟨k%8,h8⟩ hhit
  have hkodd : k%2=1 := by
    have H2 := Nat.mod_mod_of_dvd k (by decide : 2∣8)
    rcases hu with rfl|rfl <;> omega
  have hlin' : (5*k+u)%8=0 := by
    have H1 : (5*k)%8=(5*(k%8))%8 := by rw [Nat.mul_mod,show 5%8=5 by decide]
    rwa [Nat.add_mod,H1,←Nat.add_mod]
  refine ⟨?_,?_⟩
  · intro hn
    have hv : 0<2^(a-2) := Nat.pow_pos (by decide)
    have Hm := Nat.mod_eq_zero_of_dvd hn
    rw [hk,Nat.mul_comm 2 (2^(a-2)),Nat.mul_mod_mul_left,hkodd,Nat.mul_one] at Hm
    omega
  · rw [hk,Nat.mul_left_comm 5 (2^(a-2)),Nat.mul_comm u (2^(a-2)),←Nat.mul_add,Nat.mul_comm 8 (2^(a-2))]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero hlin')

end Stage55
#print axioms Stage55.equationLink55
#print axioms Stage55.binaryRule55
#print axioms Stage55.smallBitLinear55
