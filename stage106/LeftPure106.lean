import FinitePure106

/-! A lower bound on the complementary left factor. -/
namespace Stage106
set_option maxHeartbeats 1500000

theorem leftPure106 {x y u : ℕ} (hx : 6≤x) (hxy : x<y)
    (hc : x+1∣y+1) (hr : x+2∣y+2) (ha : x^6=y*u) (hb : y+2∣(x+2)^6) :
    6*x≤u := by
  by_contra! h
  have hu : 0<u := Nat.pos_of_mul_pos_left (a:=y) (by rw [←ha]; positivity)
  have hc' : x+1 ∣ u+1 := by
    have mod1 : x^2 ≡ 1 [MOD x+1] := by
      have hh : x^2=1+(x+1)*(x-1) := by
        have := congrArg ((x+1)* ·) (Nat.sub_add_cancel (show 1≤x by omega))
        linarith
      rw [hh]
      simpa only [add_zero] using (dvd_mul_right _ _).modEq_zero_nat.add_left _
    have h6 : x^6 ≡ 1 [MOD x+1] := by
      simpa only [←pow_mul,one_pow] using mod1.pow 3
    have hm := (dvd_mul_of_dvd_left hc u).modEq_zero_nat
    rw [show (y+1)*u=x^6+u by linarith only [ha]] at hm
    exact Nat.modEq_zero_iff_dvd.mp (by rw [add_comm u 1]; exact (h6.add_right u).symm.trans hm)
  obtain ⟨k,hk⟩ := hc'
  rw [mul_comm] at hk
  have hk0 : 0<k := Nat.pos_of_mul_pos_right (b:=x+1) (by omega)
  have hk1 : k≤6 := by nlinarith
  have he : x+2∣2*u+64 := by
    have hh := dvd_mul_of_dvd_left hr u
    rw [show (y+2)*u=x^6+2*u by linarith only [ha]] at hh
    have mod2 : x^2 ≡ 4 [MOD x+2] := by
      have hh : x^2=4+(x+2)*(x-2) := by
        have := congrArg ((x+2)* ·) (Nat.sub_add_cancel (show 2≤x by omega))
        linarith
      rw [hh]
      simpa only [add_zero] using (dvd_mul_right _ _).modEq_zero_nat.add_left _
    have h6 : x^6 ≡ 64 [MOD x+2] := by
      simpa only [←pow_mul] using mod2.pow 3
    exact Nat.modEq_zero_iff_dvd.mp (by rw [add_comm (2*u) 64]; exact (h6.add_right (2*u)).symm.trans hh.modEq_zero_nat)
  have ht : x+2∣62-2*k := by
    have hs : 2*u+64 = (x+2)*(2*k)+(62-2*k) := by
      have hh := Nat.sub_add_cancel (show 2*k≤62 by omega)
      linarith only [hh,hk]
    rw [hs] at he
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp he
  have hh := Nat.le_of_dvd (show 0<62-2*k by omega) ht
  exact lowLeftPure106 hx (by omega) hk0 hk1 hu hxy hk ha
    (by simpa using Nat.dvd_sub hr (dvd_refl (x+2))) hb

end Stage106
