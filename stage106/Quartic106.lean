import Roots106

/-! If neither endpoint loses multiplicity, at least one endpoint
has a rise above four, regardless of the center multiplicities. -/
namespace Stage106
open Stage98 Stage95
set_option maxHeartbeats 2200000

private theorem fifthSize106 {x : ℕ} (hx : 6≤x) :
    4*(x+2)^5 < 4*x^5+(7*x*(x+2))^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hx
  linarith only [show 0≤n by omega,show 0≤n^2 by positivity,
    show 0≤n^3 by positivity,show 0≤n^4 by positivity]

private theorem sizeFourth106 {x y v z M : ℕ} (hx : 6≤x) (hxy : x<y)
    (hv : y*v=x^4) (hz : (y+2)*z=(x+2)^4)
    (hl : 7*x*(x+2)≤M) (hu : M≤2*(y-x))
    (hc : 2*((x+2)*z) ≡ 2*(x*v+16*(x+1)) [MOD M]) :
    (x+2)*z=x*v+16*(x+1) := by
  have hh : M≤2*y := by omega
  rcases lt_trichotomy ((x+2)*z) (x*v+16*(x+1)) with ha | ha | ha
  · have hb := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 ha.le)).mp hc
    have hm := Nat.le_of_dvd (show 0<2*(x*v+16*(x+1))-2*((x+2)*z) by omega) hb
    have h1 : v ≤ z := by
      by_contra! h
      have hh' : v≤x^3 := by
        apply Nat.le_of_mul_le_mul_left _ (by omega : 0<y)
        rw [hv,show x^4=x*x^3 by ring]
        exact Nat.mul_le_mul_right _ hxy.le
      linarith only [hv,hz,Nat.mul_le_mul_left (y+2) h.le,hh',show 0≤x^2 by positivity,
        show 0≤x^3 by positivity,show 0≤x by omega]
    have h2 : M+2*((x+2)*z) ≤ 2*(x*v+16*(x+1)) := by omega
    nlinarith only [h2,hl,Nat.mul_le_mul_left x h1,show 0≤z by omega,hx,
      Nat.mul_le_mul_left x hx]
  · exact ha
  have hb := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 ha.le)).mp hc.symm
  have hm := Nat.le_of_dvd (show 0<2*((x+2)*z)-2*(x*v+16*(x+1)) by omega) hb
  have h1 : M+2*(x*v)≤2*((x+2)*z) := by omega
  have h2 := Nat.mul_le_mul_left (2*y) h1
  have h3 := Nat.mul_le_mul hh (le_refl M)
  have h4 := Nat.pow_le_pow_left hl 2
  linarith only [h2,h3,h4,fifthSize106 hx,congrArg (x * ·) hv,congrArg ((x+2)* ·) hz,
    show 0≤x*z by positivity,show 0≤z by omega]

theorem fourthEdges106 {x y : ℕ} (hx : 6≤x) (hxy : x<y)
    (hg : 6≤(x+1).gcd (y+1))
    (h0 : x∣y) (h2 : x+2∣y+2) (u0 : y∣x^4) (u2 : y+2∣(x+2)^4) : False := by
  obtain ⟨v,hv⟩ := u0
  obtain ⟨z,hz⟩ := u2
  obtain ⟨d,hd,hd',hm⟩ := modulus106 hxy hg h0 h2
  have hl := Nat.mul_le_mul_right (x+2) (Nat.mul_le_mul_right x hd)
  have hu := Nat.le_of_dvd (by omega : 0<2*(y-x)) hm
  exact nonzeroEdges106 hx hxy h0 h2 hv.symm hz.symm
    (sizeFourth106 hx hxy hv.symm hz.symm hl hu (remainder106 hxy hv.symm hz.symm hd' hm))

theorem endpointFour106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (h0 : x∣y) (h2 : x+2∣y+2) :
    ¬ y∣x^4 ∨ ¬ y+2∣(x+2)^4 := by
  have hx6 : 6≤x := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  by_contra! h
  exact fourthEdges106 hx6 hxy (six106 hx hxy hs (by decide : 1≤2)) h0 h2 h.1 h.2
end Stage106
