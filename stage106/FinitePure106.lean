import RiseMultiplier96

/-! Small coefficient exclusions for the two endpoint sixth powers.
The tests use kernel reduction, with no external input. -/
namespace Stage106
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private def smallLeft (x k : ℕ) : Bool :=
  let u := k*(x+1)-1
  let y := x^6/u
  !(x^6%u==0 && (y-x)%(x+2)==0 && (x+2)^6%(y+2)==0 && x<y)

theorem lowLeftPure106 {x k y u : ℕ} (hx : 6≤x) (hx' : x≤62)
    (hk : 0<k) (hk' : k≤6) (hu : 0<u) (hxy : x<y)
    (he : u+1=k*(x+1)) (h : x^6=y*u) (ha : x+2∣y-x) (hb : y+2∣(x+2)^6) : False := by
  have hh : ∀ i : Fin 63, ∀ j : Fin 7, 6 ≤ i.val → 0<j.val → smallLeft i.val j.val = true := by decide
  have ht := hh ⟨x,by omega⟩ ⟨k,by omega⟩ hx hk
  unfold smallLeft at ht
  dsimp only at ht
  rw [←he,Nat.add_sub_cancel,h,Nat.mul_div_cancel _ hu] at ht
  have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left u y)
  simp [h0,Nat.mod_eq_zero_of_dvd ha,Nat.mod_eq_zero_of_dvd hb,hxy] at ht

private def smallBoth (x t : ℕ) : Bool :=
  !(2*x^5%(2+t*(x+1)*(x+2))==0 && 2*(x+2)^5%(2+t*x*(x+1))==0)

theorem lowBothPure106 {x t : ℕ} (hx : 6≤x) (hx' : x≤199)
    (ht : 0<t) (ht' : t≤68)
    (ha : 2+t*(x+1)*(x+2)∣2*x^5) (hb : 2+t*x*(x+1)∣2*(x+2)^5) : False := by
  have hh : ∀ i : Fin 200, ∀ j : Fin 69, 6 ≤ i.val → 0<j.val → smallBoth i.val j.val = true := by decide
  have h := hh ⟨x,by omega⟩ ⟨t,by omega⟩ hx ht
  simp [smallBoth,Nat.mod_eq_zero_of_dvd ha,Nat.mod_eq_zero_of_dvd hb] at h

end Stage106
