import ResonanceHermite107

/-! If all three lower squares divide, pairwise coprimality makes the
second-order quotient an integer. It is even and cannot be 2 or 4. -/
namespace Stage107
open Stage95 Stage96 Stage98 Stage106
set_option maxHeartbeats 2300000

theorem integralHermite107 {x y : ℕ} (hx : 0<x)
    (h0 : x^2∣y) (hc : (x+1)^2∣y+1) (h2 : (x+2)^2∣y+2) :
    Odd x ∧ ∃ r : ℕ, 0<r ∧
       2*(y+1)+3*(x+1)^5=r*(block95 x)^2+5*(x+1)^3 := by
  have ho : Odd x := by
    rw [Nat.odd_iff]
    by_contra! h
    have hu := (pow_dvd_pow_of_dvd (by omega : 2∣x) 2).trans h0
    have hv := (pow_dvd_pow_of_dvd (by omega : 2∣x+2) 2).trans h2
    omega
  have hh : 5<3*(x+1)^2 := by nlinarith
  have hge : 5*(x+1)^3 < 2*(y+1)+3*(x+1)^5 := by
    linarith only [Nat.mul_lt_mul_of_pos_right hh (show 0<(x+1)^3 by positivity),show 0≤2*(y+1) by positivity]
  obtain ⟨M,hM⟩ := Nat.exists_eq_add_of_le hge.le
  have h1 : x^2∣M := by
    have he : M=2*y+x^2*(3*x^3+15*x^2+25*x+15) := by linarith only [hM]
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_right _ _)
  have hc' : (x+1)^2∣M := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right
      (pow_dvd_pow (x+1) (by decide : 2≤3)) 5)).mp
    rw [←hM]
    exact dvd_add (dvd_mul_of_dvd_right hc _)
      (dvd_mul_of_dvd_right (pow_dvd_pow (x+1) (by decide : 2≤5)) 3)
  have h2' : (x+2)^2∣M := by
    have he : M+(x+2)^2*6=2*(y+2)+(x+2)^2*(3*x^3+3*x^2+x+5) := by linarith only [hM]
    apply (Nat.dvd_add_left (dvd_mul_right ((x+2)^2) 6)).mp
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_right _ _)
  have hprod : (block95 x)^2∣M := by
    have a : x.Coprime (x+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
    have b : x.Coprime (x+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ho)
    have c : (x+1).Coprime (x+2) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (x+1))
    rw [block95,mul_pow,mul_pow]
    exact (((b.pow_left 2).pow_right 2).mul_left ((c.pow_left 2).pow_right 2)).mul_dvd_of_dvd_of_dvd
      (((a.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd h1 hc') h2'
  obtain ⟨r,hr⟩ := hprod
  refine ⟨ho,r,Nat.pos_of_mul_pos_left (a:=(block95 x)^2) (by omega),?_⟩
  rw [hM,hr,add_comm,mul_comm _ r]

end Stage107
