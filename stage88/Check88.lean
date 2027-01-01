import Block1R0_88
import Block1R1_88
import Block1R2_88
import Block1R3_88
import Block5R0_88
import Block5R1_88
import Block5R2_88
import Block5R3_88
import Reach88
import Pairs87

namespace Stage88
set_option maxHeartbeats 1500000

def Checks88 : Prop :=
  ∀ A r : ℕ, (A = 1 ∨ A = 5) → r < 4 → block88 A r = true

theorem checked88 : Checks88 := by
  intro A r hA hr
  rcases hA with rfl|rfl <;> interval_cases r
  · exact block1R0_88
  · exact block1R1_88
  · exact block1R2_88
  · exact block1R3_88
  · exact block5R0_88
  · exact block5R1_88
  · exact block5R2_88
  · exact block5R3_88

theorem force88 {A B d u R T t : ℕ} (hc : Checks88) (hA : A = 1 ∨ A = 5)
    (hpair : (6*B,u) ∈ Stage87.pairs87) (hd : d < 6*B) (ho : Odd d)
    (hg : B.Coprime d) (H : Witness88 A B d u R T)
    (hT : T+u ≡ t [MOD 2661120]) : 23 ≤ u ∧ 21000 ≤ t := by
  obtain ⟨i,hi,hi'⟩ := List.mem_flatMap.mp hpair
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hi'
  have hb := List.all_eq_true.mp (hc A (i%4) hA (by omega)) i hi
  change (i%4 != i%4 || batch88 A i) = true at hb
  have hb : batch88 A i = true := (Bool.or_eq_true _ _ |>.mp hb).resolve_left (by simp)
  have hc' : chart88 A (j+1) (3*(2*i+3)) = true := List.all_eq_true.mp hb j hj
  have hfst : 6*(j+1)=6*B := congrArg Prod.fst he
  have hsnd : 3*(2*i+3)=u := congrArg Prod.snd he
  rw [show j+1=B by omega,hsnd] at hc'
  have ht : test88 A B d u = true := List.all_eq_true.mp hc' d (List.mem_range.mpr hd)
  simp only [test88,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ht
  rcases ht with (h|h)|h
  · have := Nat.odd_iff.mp ho
    omega
  · exact (h hg.gcd_eq_one).elim
  have hl : lateTest88 u (proj88 2661120 R T) = true :=
    List.all_eq_true.mp h _ (rowsSound88 H)
  simp only [lateTest88,proj88,Nat.mod_add_mod,Bool.and_eq_true,decide_eq_true_eq] at hl
  change (T+u)%2661120=t%2661120 at hT
  rw [hT] at hl
  exact ⟨hl.1,hl.2.trans (Nat.mod_le _ _)⟩

end Stage88
#print axioms Stage88.checked88
#print axioms Stage88.force88
