import Std
namespace Stage60
def remaining60 : List (Nat × Nat × Nat) := [
  (3,720720,1),
  (3,720720,5),
  (3,720720,7),
  (3,720720,11),
  (3,1081080,1),
  (3,1081080,3),
  (3,1081080,5),
  (3,1081080,7),
  (3,1441440,1),
  (3,1441440,5),
  (3,2162160,1),
  (3,2162160,3),
  (3,2882880,1),
  (3,2882880,2),
  (3,4324320,1),
  (3,8648640,0),
  (9,720720,1),
  (9,720720,5),
  (9,720720,11),
  (9,1081080,1),
  (9,1081080,3),
  (9,1081080,5),
  (9,1081080,7),
  (9,1441440,1),
  (9,1441440,5),
  (9,2162160,1),
  (9,2162160,3),
  (9,2882880,1),
  (9,2882880,2),
  (9,4324320,1),
  (9,8648640,0)]
theorem labels60 : remaining60.length=31 ∧
    remaining60.all (fun r => 720720≤r.2.1 && r.2.1%360360==0)=true := by native_decide

theorem forcedDiv60 (u A z B : Nat) (h : (u,A,z)∈remaining60)
    (hAB : A∣B) (hB : 0<B) : 360360∣B ∧ 720720≤B := by
  have H := List.all_eq_true.mp labels60.2 _ h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at H
  exact ⟨Nat.dvd_trans (Nat.dvd_of_mod_eq_zero H.2) hAB,Nat.le_trans H.1 (Nat.le_of_dvd hB hAB)⟩

theorem forcedA60 (a B E : Nat) (ha : 5≤a) (hao : a%2=1)
    (hB : 360360∣B) (hcop : a.gcd B=1) (hdy : 2^(a-2)∣E) :
    17≤a ∧ 32768∣E := by
  have hg := Nat.dvd_gcd (Nat.gcd_dvd_left a 360360)
    (Nat.dvd_trans (Nat.gcd_dvd_right a 360360) hB)
  rw [hcop] at hg
  have h1 := Nat.dvd_one.mp hg
  have h17 : 17≤a := by
    by_cases h : 17≤a
    · exact h
    · have H : a=5 ∨ a=7 ∨ a=9 ∨ a=11 ∨ a=13 ∨ a=15 := by omega
      rcases H with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
  exact ⟨h17,Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 15≤a-2 by omega)) hdy⟩

#print axioms Stage60.labels60
#print axioms Stage60.forcedDiv60
#print axioms Stage60.forcedA60
end Stage60
