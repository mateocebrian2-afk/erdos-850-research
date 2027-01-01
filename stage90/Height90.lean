import Band90
import General90
namespace Stage90
set_option maxHeartbeats 2500000


private theorem formToHeight90 {x y e : ℕ} (he : 0 < e) {f : ℤ} (hnz : f ≠ 0)
    (hd : ((y:ℤ)*(y+1)*(y+2))^3 ∣ 8*((e:ℤ)^3*f))
    (hl : 0 < 1893375*((x:ℤ)+1)^17+f) (hu : 0 < 1893375*((x:ℤ)+1)^17-f) :
    (y*(y+1)*(y+2))^3 < 15147000*(x+1)^17*e^3 := by
  have hd' : (y*(y+1)*(y+2))^3 ∣ 8*(e^3*f.natAbs) := by
    have hg : (((y*(y+1)*(y+2))^3:ℕ):ℤ) ∣ 8*((e:ℤ)^3*f) := by push_cast; exact hd
    have he' := Int.natAbs_dvd_natAbs.mpr hg
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at he'
    exact he'
  have hf : 0 < f.natAbs := Int.natAbs_pos.mpr hnz
  apply lt_of_le_of_lt (Nat.le_of_dvd (show 0<8*(e^3*f.natAbs) by positivity) hd')
  have hlt : (f.natAbs:ℤ) < 1893375*((x:ℤ)+1)^17 := by
    rw [Int.natCast_natAbs]
    exact abs_lt.mpr ⟨neg_lt_iff_pos_add.mpr (by rw [add_comm]; exact hl),sub_pos.mp hu⟩
  have hh : f.natAbs < 1893375*(x+1)^17 := by exact_mod_cast hlt
  have hh' := Nat.mul_lt_mul_of_pos_left hh (show 0<e^3 by positivity)
  exact (Nat.mul_lt_mul_of_pos_left hh' (by decide : 0<8)).trans_eq (by ring)

theorem bandHeight90 {x y e : ℕ} (he : 0 < e) (hx : 0 < x) (hxy : x < y)
    (hy : y+1 ≤ (x+1)^2) (H : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^5)
    (hnz : growthForm90 ((x:ℤ)+1) ((y:ℤ)+1) ≠ 0) :
    (y*(y+1)*(y+2))^3 < 15147000*(x+1)^17*e^3 := by
  have hx' : (2:ℤ) ≤ x+1 := by omega
  have hy0 : 0 < y := by omega
  have hy' : (0:ℤ) < y+1 := by omega
  have hxy' : (y:ℤ)+1 ≤ ((x:ℤ)+1)^2 := by exact_mod_cast hy
  let f := growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)
  have h0 := leftForm90 (x:=(x:ℤ)) (y:=(y:ℤ)) (e:=(e:ℤ))
    (by exact_mod_cast H 0 (by decide))
  have h1 := centerForm90 (x:=(x:ℤ)+1) (y:=(y:ℤ)+1) (e:=(e:ℤ))
    (by exact_mod_cast H 1 (by decide))
  have h2 := rightForm90 (x:=(x:ℤ)+2) (y:=(y:ℤ)+2) (e:=(e:ℤ))
    (by exact_mod_cast H 2 (by decide))
  rw [show (x:ℤ)+2-1=x+1 by ring, show (y:ℤ)+2-1=y+1 by ring] at h2
  have hd := join90 (f:=(e:ℤ)^3*f) hy0 h0 h1 h2
  have hl := lowerBand90 hx' hy' hxy'
  have hu := upperBand90 hx' hy' hxy'
  exact formToHeight90 he hnz hd hl hu
end Stage90
#print axioms Stage90.bandHeight90

