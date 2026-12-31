import Binary55
namespace Stage59
open Stage51 Stage55
set_option maxHeartbeats 0
/-- Direct finite checks of the eight possible normalized exponents. -/
theorem smallBit5u3 : ∀ k : Fin 8, (3^(8*k.val)*33^3)%256=1 → (5*k.val+3)%8=0 := by native_decide
theorem smallBit5u9 : ∀ k : Fin 8, (3^(8*k.val)*33^9)%256=1 → (5*k.val+9)%8=0 := by native_decide
theorem smallBit7u3 : ∀ k : Fin 8, (3^(32*k.val)*129^3)%1024=1 → (5*k.val+3)%8=0 := by native_decide
theorem smallBit7u9 : ∀ k : Fin 8, (3^(32*k.val)*129^9)%1024=1 → (5*k.val+9)%8=0 := by native_decide

theorem smallBitLinear59 (a u E : Nat) (ha : a=5 ∨ a=7) (hu : u=3 ∨ u=9)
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
    · exact smallBit5u3 ⟨k%8,h8⟩ hhit
    · exact smallBit5u9 ⟨k%8,h8⟩ hhit
    · exact smallBit7u3 ⟨k%8,h8⟩ hhit
    · exact smallBit7u9 ⟨k%8,h8⟩ hhit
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

end Stage59
#print axioms Stage59.smallBitLinear59
