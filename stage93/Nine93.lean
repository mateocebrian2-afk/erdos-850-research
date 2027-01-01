import Cut91
/- The local normalization from Nine92 only needs 3^16 for this application. -/

namespace Stage93
open Stage90
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

private theorem residueEnd (k : ℤ) : ¬ (9:ℤ) ∣ 8*(-748)*k^3-16 := by
  intro h
  have t := Int.emod_eq_zero_of_dvd h
  rw [Int.sub_emod, Int.mul_emod, show k^3=k*k*k by ring,Int.mul_emod (k*k) k,Int.mul_emod k k] at t
  have hh : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨
      k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
  rcases hh with h|h|h|h|h|h|h|h|h <;> rw [h] at t <;> revert t <;> decide

private theorem residueMid (k : ℤ) : ¬ (9:ℤ) ∣ 8*1020*k^3+2 := by omega

private theorem normalize {x y k A B C D t : ℤ} (hy : 0 < y)
    (hk : 3*x^5 = y*k)
    (he : 2*(y*t)^3 = 8*3^3*(x^15*A + x^10*y*B + x^5*y^2*C + y^3*D)) :
    (9 : ℤ) ∣ 8*(k^3*A + 3*k^2*B) - 2*t^3 := by
  have he' : 2*t^3 = 8*(k^3*A + 3*k^2*B + 9*k*C + 27*D) := by
    apply mul_left_cancel₀ (show y^3 ≠ 0 by positivity)
    calc
      _ = 2*(y*t)^3 := by ring
      _ = _ := he
      _ = 8*((3*x^5)^3*A + 3*(3*x^5)^2*y*B + 9*(3*x^5)*y^2*C + 27*y^3*D) := by ring
      _ = _ := by rw [hk]; ring
  exact ⟨-8*(k*C+3*D), by rw [he']; ring⟩

private theorem leftNine {x y : ℤ} (hy : 0 < y) (hd : y ∣ 3*x^5)
    (hx9 : 9 ∣ x) (hy9 : 9 ∣ y)
    (H : 2*(y*((y+1)*(y+2)))^3 = 8*3^3*growthForm90 (x+1) (y+1)) : False := by
  obtain ⟨k,hk⟩ := hd
  have hh := normalize (A:=(-13*x^2 - 221*x - 748)) (B:=(-6460*x^4 - 61880*x^3 - 198016*x^2 - 334152*x - 233376))
    (C:=(14280*x^8 + 185640*x^7 + 897260*x^6 + 3014440*x^5 + 8070920*x^4 + 18378360*x^3 + 31155696*x^2 + 32078592*x + 16039296)) (D:=(437580*x^10 - 364650*x^9*y + 2917200*x^9 - 3281850*x^8*y + 8848840*x^8 - 15315300*x^7*y + 9529520*x^7 + 1392300*x^6*y^2 - 38984400*x^6*y - 13242320*x^6 + 8353800*x^5*y^2 - 51484160*x^5*y - 46781280*x^5 + 20420400*x^4*y^2 - 27227200*x^4*y - 49008960*x^4 + 994500*x^3*y^3 + 31956600*x^3*y^2 + 22824880*x^3*y - 8592480*x^3 - 2065500*x^2*y^4 - 11475000*x^2*y^3 - 3801200*x^2*y^2 + 4479840*x^2*y - 1233792*x^2 + 1893375*x*y^5 + 11016000*x*y^4 + 23470200*x*y^3 + 29158400*x*y^2 + 19408560*x*y + 4582656*x + 1893375*y^5 + 12489000*y^4 + 31792200*y^3 + 40178080*y^2 + 25161840*y + 6179328))
    (t:=(y+1)*(y+2)) hy hk (by rw [H]; unfold growthForm90; ring)
  obtain ⟨a,rfl⟩ := hx9
  obtain ⟨b,rfl⟩ := hy9
  obtain ⟨w,hw⟩ := hh
  apply residueEnd k
  refine ⟨w-(-113024160*a^4*k^2 - 120294720*a^3*k^2 - 936*a^2*k^3 - 42771456*a^2*k^2 - 1768*a*k^3 - 8019648*a*k^2 - 118098*b^6 - 118098*b^5 - 48114*b^4 - 10206*b^3 - 1188*b^2 - 72*b - 622336*k^2), ?_⟩
  rw [mul_sub, ←hw]
  ring

private theorem centerNine {x y : ℤ} (hy : 0 < y) (hd : y ∣ 3*x^5)
    (hx9 : 9 ∣ x) (hy9 : 9 ∣ y)
    (H : 2*(y*((y-1)*(y+1)))^3 = 8*3^3*growthForm90 (x) (y)) : False := by
  obtain ⟨k,hk⟩ := hd
  have hh := normalize (A:=(1020 - 13*x^2)) (B:=(-6460*x^4 + 18564*x^2 + 291720))
    (C:=(14280*x^8 - 216580*x^6 - 1166880*x^4 - 350064*x^2)) (D:=(437580*x^10 - 364650*x^9*y + 2285140*x^8 - 2187900*x^7*y + 1392300*x^6*y^2 + 742560*x^6 - 1361360*x^5*y - 464100*x^4*y^2 + 1113840*x^4 + 994500*x^3*y^3 - 1219920*x^3*y - 2065500*x^2*y^4 + 3573400*x^2*y^2 - 1454112*x^2 + 1893375*x*y^5 - 3610800*x*y^3 + 1709520*x*y - 592500*y^4 + 1163280*y^2 - 570240))
    (t:=(y-1)*(y+1)) hy hk (by rw [H]; unfold growthForm90; ring)
  obtain ⟨a,rfl⟩ := hx9
  obtain ⟨b,rfl⟩ := hy9
  obtain ⟨w,hw⟩ := hh
  apply residueMid k
  refine ⟨w-(-113024160*a^4*k^2 - 936*a^2*k^3 + 4009824*a^2*k^2 - 118098*b^6 + 4374*b^4 - 54*b^2 + 777920*k^2), ?_⟩
  rw [mul_sub, ←hw]
  ring

private theorem rightNine {x y : ℤ} (hy : 0 < y) (hd : y ∣ 3*x^5)
    (hx9 : 9 ∣ x) (hy9 : 9 ∣ y)
    (H : 2*(y*((y-2)*(y-1)))^3 = 8*3^3*growthForm90 (x-1) (y-1)) : False := by
  obtain ⟨k,hk⟩ := hd
  have hh := normalize (A:=(-13*x^2 + 221*x - 748)) (B:=(-6460*x^4 + 61880*x^3 - 198016*x^2 + 334152*x - 233376))
    (C:=(14280*x^8 - 185640*x^7 + 897260*x^6 - 3014440*x^5 + 8070920*x^4 - 18378360*x^3 + 31155696*x^2 - 32078592*x + 16039296)) (D:=(437580*x^10 - 364650*x^9*y - 2917200*x^9 + 3281850*x^8*y + 8848840*x^8 - 15315300*x^7*y - 9529520*x^7 + 1392300*x^6*y^2 + 38984400*x^6*y - 13242320*x^6 - 8353800*x^5*y^2 - 51484160*x^5*y + 46781280*x^5 + 20420400*x^4*y^2 + 27227200*x^4*y - 49008960*x^4 + 994500*x^3*y^3 - 31956600*x^3*y^2 + 22824880*x^3*y + 8592480*x^3 - 2065500*x^2*y^4 + 11475000*x^2*y^3 - 3801200*x^2*y^2 - 4479840*x^2*y - 1233792*x^2 + 1893375*x*y^5 - 11016000*x*y^4 + 23470200*x*y^3 - 29158400*x*y^2 + 19408560*x*y - 4582656*x - 1893375*y^5 + 12489000*y^4 - 31792200*y^3 + 40178080*y^2 - 25161840*y + 6179328))
    (t:=(y-2)*(y-1)) hy hk (by rw [H]; unfold growthForm90; ring)
  obtain ⟨a,rfl⟩ := hx9
  obtain ⟨b,rfl⟩ := hy9
  obtain ⟨w,hw⟩ := hh
  apply residueEnd k
  refine ⟨w-(-113024160*a^4*k^2 + 120294720*a^3*k^2 - 936*a^2*k^3 - 42771456*a^2*k^2 + 1768*a*k^3 + 8019648*a*k^2 - 118098*b^6 + 118098*b^5 - 48114*b^4 + 10206*b^3 - 1188*b^2 + 72*b - 622336*k^2), ?_⟩
  rw [mul_sub, ←hw]
  ring

/-- The normalized quotient cannot be two at an entry carrying 3^16. -/
theorem nine93 {x y i : ℕ} (hy : 0 < y) (hi : i ≤ 2)
    (hd : y+i ∣ 3*(x+i)^5) (hd3 : 3^16 ∣ y+i)
    (H : 2*((y:ℤ)*(y+1)*(y+2))^3 = 8*3^3*growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)) :
    False := by
  have ha : 9 ∣ x+i := by
    have d : 3*3^15 ∣ 3*(x+i)^5 := hd3.trans hd
    have e := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) d
    exact (Nat.pow_dvd_pow_iff (by decide : 5 ≠ 0)).mp ((by decide : (9:ℕ)^5 ∣ 3^15).trans e)
  have hb : 9 ∣ y+i := (by decide : (9:ℕ) ∣ 3^16).trans hd3
  have a : (9:ℤ) ∣ (x:ℤ)+i := by exact_mod_cast ha
  have b : (9:ℤ) ∣ (y:ℤ)+i := by exact_mod_cast hb
  have d : (y:ℤ)+i ∣ 3*((x:ℤ)+i)^5 := by exact_mod_cast hd
  have u : 0 < (y:ℤ)+i := by omega
  rw [show (8:ℤ)*3^3=216 by decide] at H
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · apply leftNine u d a b
    push_cast
    simp only [add_zero]
    rw [←H]
    ring
  · apply centerNine u d a b
    push_cast
    rw [← H]
    ring
  · apply rightNine u d a b
    push_cast
    rw [show (x:ℤ)+2-1=x+1 by ring, show (y:ℤ)+2-1=y+1 by ring, ←H]
    ring

end Stage93
#print axioms Stage93.nine93
