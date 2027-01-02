import All104

/-! A center in the scaled cubic interval forces both endpoint
gcds to be small compared with the cube cofactor. -/
namespace Stage105
open Stage98 Stage99
set_option maxHeartbeats 1300000

theorem parityCube105 {x y j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hj : j=0 ∨ j=2)
    (hc : (x+1)^3∣y+1) (ht : (y+1)^2∣(x+1)^7)
    (hv : y+j ≤ ((x+j).gcd (y+j))^4) : False := by
  obtain ⟨Z,hZ⟩ := hc
  have hz : 0<Z := Nat.pos_of_mul_pos_left (a:=(x+1)^3) (by rw [←hZ]; omega)
  have hz1 : 1<Z := by
    by_contra! h
    rw [show Z=1 by omega,mul_one] at hZ
    exact rankTwo98 hx hxy hs (by decide : 1≤2) (by decide : 0<3) (by decide : 0<1)
      (by rw [pow_one,←hZ])
  have hd : Z^2∣x+1 := by
    rw [hZ,mul_pow,show (x+1)^7=((x+1)^3)^2*(x+1) by ring] at ht
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) ht
  have hz2 := Nat.le_of_dvd (show 0<x+1 by omega) hd
  obtain ⟨h1,h2,_⟩ := spanRows99 hxy
  have hu : Z ≡ 1 [MOD span99 x y] := by
    rw [hZ,show (x+1)*((x+1)^3*Z)=((x+1)^2)^2*Z by ring] at h2
    simpa only [one_pow,one_mul] using (((h1.pow 2).mul_right Z).symm.trans h2)
  have ha : (x+j).gcd (y+j) ∣ span99 x y := by
    rcases hj with rfl|rfl
    · exact Nat.dvd_lcm_left _ _
    exact Nat.dvd_lcm_right _ _
  have hb : (x+j).gcd (y+j) ≤ Z-1 :=
    Nat.le_of_dvd (by omega) (ha.trans ((Nat.modEq_iff_dvd' hz1.le).mp hu.symm))
  have hg : ((x+j).gcd (y+j))^4 < (x+1)^2 := by
    apply lt_of_lt_of_le (Nat.pow_lt_pow_left (show (x+j).gcd (y+j)<Z by omega)
      (by decide : 4≠0))
    rw [show Z^4=(Z^2)^2 by ring]
    exact Nat.pow_le_pow_left hz2 _
  have hc' : (x+1)^3 ≤ y+1 := by rw [hZ]; exact Nat.le_mul_of_pos_right _ hz
  have hlt : (x+1)^2 < (x+1)^3 :=
    Nat.pow_lt_pow_right (by omega) (by decide)
  omega

end Stage105
