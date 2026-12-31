import Std
namespace Stage48
def candidates53 : List Nat := (List.range 53).filter fun a => a≥17 && Nat.gcd a 5040==1
theorem list53 : candidates53=[17,19,23,29,31,37,41,43,47] := by native_decide

theorem high53 (a B E : Nat) (ha : 17≤a) (hB : 5040∣B) (hc : Nat.gcd a B=1)
    (h17 : a≠17) (h19 : a≠19) (h23 : a≠23) (h29 : a≠29) (h31 : a≠31) (h37 : a≠37) (h41 : a≠41) (h43 : a≠43) (h47 : a≠47)
    (hE : 2^(a-2)∣E) : 53≤a ∧ 2251799813685248∣E := by
  let g := Nat.gcd a 5040
  have gd : g∣a := Nat.gcd_dvd_left _ _
  have gB : g∣B := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hB
  have gg := Nat.dvd_gcd gd gB
  rw [hc] at gg
  have g1 : Nat.gcd a 5040=1 := Nat.dvd_one.mp gg
  have h53 : 53≤a := by
    by_cases h : a<53
    · have hmem : a∈candidates53 := by
        simp [candidates53, List.mem_filter, List.mem_range, h, ha, g1]
      rw [list53] at hmem
      simp at hmem
      omega
    · omega
  have he : a-2=51+(a-53) := by omega
  rw [he,Nat.pow_add] at hE
  exact ⟨h53,Nat.dvd_trans (show 2251799813685248∣2^51*2^(a-53) from Nat.dvd_mul_right _ _) hE⟩

theorem pLower (T p : Nat) (hT : 0<T) (hdiv : 2251799813685248∣T)
    (ht : T<2*p) : 1125899906842624<p := by
  have h := Nat.le_of_dvd hT hdiv
  omega

end Stage48
#print axioms Stage48.list53
#print axioms Stage48.high53

#print axioms Stage48.pLower
