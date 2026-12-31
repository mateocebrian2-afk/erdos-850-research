import Std
namespace Stage47

theorem noCommon (k a B : Nat) (hc : Nat.gcd a B=1) (hk : 1<k)
    (ha : k∣a) (hb : k∣B) : False := by
  have hd := Nat.dvd_gcd ha hb
  rw [hc] at hd
  have he := Nat.dvd_one.mp hd
  omega

/-- If the multiplier is a divisor of a, the gcd-growing chart step is impossible.
    Only the affine k children need to be tested. -/
theorem affineOnly (a B A A' k : Nat) (hc : Nat.gcd a B=1)
    (hk : 1<k) (ha : k∣a) (hB : A'∣B) (hstep : A'=A ∨ A'=A*k) : A'=A := by
  rcases hstep with h|h
  · exact h
  · exfalso
    have hd : k∣A' := by rw [h]; exact Nat.dvd_mul_left _ _
    exact noCommon k a B hc hk ha (Nat.dvd_trans hd hB)

def smallCandidates : List Nat := (List.range 31).filter fun a => a≥17 && Nat.gcd a 5040==1

theorem smallList : smallCandidates=[17,19,23,29] := by native_decide

/-- The arithmetic implication of excluding the four finite a-candidates. -/
theorem high31 (a B E : Nat) (ha : 17≤a) (hB : 5040∣B) (hc : Nat.gcd a B=1)
    (h17 : a≠17) (h19 : a≠19) (h23 : a≠23) (h29 : a≠29)
    (hE : 2^(a-2)∣E) : 31≤a ∧ 536870912∣E := by
  let g := Nat.gcd a 5040
  have gd : g∣a := Nat.gcd_dvd_left _ _
  have gB : g∣B := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hB
  have gg := Nat.dvd_gcd gd gB
  rw [hc] at gg
  have g1 : Nat.gcd a 5040=1 := Nat.dvd_one.mp gg
  have h31 : 31≤a := by
    by_cases h : a<31
    · have hmem : a∈smallCandidates := by
        simp [smallCandidates, List.mem_filter, List.mem_range, h, ha, g1]
      rw [smallList] at hmem
      simp at hmem
      omega
    · omega
  have he : a-2=29+(a-31) := by omega
  rw [he,Nat.pow_add] at hE
  exact ⟨h31,Nat.dvd_trans (show 536870912∣2^29*2^(a-31) from Nat.dvd_mul_right _ _) hE⟩
def candidates37 : List Nat := (List.range 37).filter fun a => a≥17 && Nat.gcd a 5040==1
theorem list37 : candidates37=[17,19,23,29,31] := by native_decide

theorem high37 (a B E : Nat) (ha : 17≤a) (hB : 5040∣B) (hc : Nat.gcd a B=1)
    (h17 : a≠17) (h19 : a≠19) (h23 : a≠23) (h29 : a≠29) (h31 : a≠31)
    (hE : 2^(a-2)∣E) : 37≤a ∧ 34359738368∣E := by
  let g := Nat.gcd a 5040
  have gd : g∣a := Nat.gcd_dvd_left _ _
  have gB : g∣B := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hB
  have gg := Nat.dvd_gcd gd gB
  rw [hc] at gg
  have g1 : Nat.gcd a 5040=1 := Nat.dvd_one.mp gg
  have h37 : 37≤a := by
    by_cases h : a<37
    · have hmem : a∈candidates37 := by
        simp [candidates37, List.mem_filter, List.mem_range, h, ha, g1]
      rw [list37] at hmem
      simp at hmem
      omega
    · omega
  have he : a-2=35+(a-37) := by omega
  rw [he,Nat.pow_add] at hE
  exact ⟨h37,Nat.dvd_trans (show 34359738368∣2^35*2^(a-37) from Nat.dvd_mul_right _ _) hE⟩

end Stage47
#print axioms Stage47.affineOnly
#print axioms Stage47.smallList
#print axioms Stage47.high31

#print axioms Stage47.list37
#print axioms Stage47.high37
