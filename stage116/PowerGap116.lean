import Main115

/-! Simultaneous congruences at an exterior modulus. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

theorem quarticGap116 {S : Type*} [CommRing S] (X Y u v : S)
    (he : v*(Y-X)=u*X*(X^2-1))
    (h0 : (Y-1)^4=(X-1)^4) (h1 : Y^4=X^4) (h2 : (Y+1)^4=(X+1)^4) :
    48*(u-v)*(Y-X)=0 := by
  have ha : 12*(Y-X)*(Y+X)=0 := by linear_combination h2 - 2*h1 + h0
  have hb : 8*(Y-X)*(Y^2+Y*X+X^2+1)=0 := by linear_combination h2 - h0
  have hab : 24*(Y-X)*(X^2+1)=0 := by linear_combination 3*hb - 2*Y*ha
  have ht : 48*(u-v)*X*(Y-X)=0 := by
    linear_combination 24*(Y-X)*he - 2*v*ha + u*X*hab
  linear_combination 2*(u-v)*hab - X*ht

theorem unscaleGap116 {x y i m f : ℕ}
    (h : num112 x y i^f ≡ den112 x y i^f [MOD m]) :
    (y+i)^f ≡ (x+i)^f [MOD m] := by
  let g := (x+i).gcd (y+i)
  have hd : g*den112 x y i=x+i := by
    unfold den112 part95
    rw [pow_one]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hn : g*num112 x y i=y+i := by
    unfold num112 den112 part95
    rw [pow_one,Nat.gcd_comm (y+i)]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  simpa only [← mul_pow,hn,hd] using h.mul_left (g^f)


theorem powerGap116 {x y u v m f : ℕ} (hxy : x<y)
    (he : v*(y-x)=u*block95 x) (hm : m.Coprime (48*(u-v+(v-u))))
    (hf : 0<f) (hf' : f≤4)
    (hp : ∀ i : ℕ, i≤2 → num112 x y i^f ≡ den112 x y i^f [MOD m]) :
    m ∣ y-x := by
  let X := (x : ZMod m)+1
  let Y := (y : ZMod m)+1
  have eqY : ((y-x : ℕ) : ZMod m)=Y-X := by
    rw [Nat.cast_sub hxy.le]
    simp [X,Y]
  have aux (a : ℕ) (ha : f∣a) :
      (Y-1)^a=(X-1)^a ∧ Y^a=X^a ∧ (Y+1)^a=(X+1)^a := by
    obtain ⟨b,rfl⟩ := ha
    have h (i : ℕ) (hi : i≤2) : ((y : ZMod m)+i)^(f*b)=(↑x+i)^(f*b) := by
      have h' := (unscaleGap116 (hp i hi)).pow b
      rw [←ZMod.natCast_eq_natCast_iff] at h'
      push_cast at h'
      simpa only [pow_mul] using h'
    refine ⟨?_,?_,?_⟩
    · simpa [X,Y] using h 0 (by decide)
    · simpa [X,Y] using h 1 (by decide)
    · simpa [X,Y,add_assoc,one_add_one_eq_two] using h 2 (by decide)
  by_cases h3 : f∣3
  · have hc := hm.of_dvd_right (show 6∣48*(u-v+(v-u)) from
      dvd_mul_of_dvd_left (by decide) _)
    apply hc.dvd_of_dvd_mul_left
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_mul,eqY]
    obtain ⟨h0,h1,h2⟩ := aux 3 h3
    push_cast
    linear_combination h2 - 2*h1 + h0
  have h4 : f∣4 := by interval_cases f <;> first | decide | contradiction
  obtain ⟨h0,h1,h2⟩ := aux 4 h4
  have ec : (v : ZMod m)*(Y-X)=u*X*(X^2-1) := by
    have eh := congrArg (fun z : ℕ => (z:ZMod m)) he
    unfold block95 at eh
    simp only [Nat.cast_mul,eqY] at eh
    push_cast at eh
    unfold X Y at *
    linear_combination eh
  have h := quarticGap116 X Y u v ec h0 h1 h2
  apply hm.dvd_of_dvd_mul_left
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_mul,eqY]
  rcases le_total u v with hle|hle
  · rw [Nat.sub_eq_zero_of_le hle,zero_add,Nat.cast_sub hle]
    push_cast
    linear_combination -h
  · rw [Nat.sub_eq_zero_of_le hle,add_zero,Nat.cast_sub hle]
    push_cast
    exact h

end Stage116
