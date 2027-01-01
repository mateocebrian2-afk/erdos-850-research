import GrowthForm90
namespace Stage93
set_option maxHeartbeats 1500000

private theorem gcdNinth93 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.gcd (a^9) (b^9) ∣ (Nat.gcd a b)^9 := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hg' := Nat.gcd_pos_of_pos_left (b^9) (show 0<a^9 by positivity)
  apply (Nat.factorization_le_iff_dvd hg'.ne' (by positivity)).mp
  rw [Nat.factorization_gcd (by positivity) (by positivity),
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_gcd ha.ne' hb.ne']
  intro p
  simp only [Finsupp.smul_apply, Finsupp.inf_apply, smul_eq_mul]
  omega

theorem join93 {y : ℕ} {f : ℤ} (hy : 0 < y)
    (h0 : (y:ℤ)^9 ∣ f) (h1 : ((y:ℤ)+1)^9 ∣ f) (h2 : ((y:ℤ)+2)^9 ∣ f) :
    ((y:ℤ)*(y+1)*(y+2))^9 ∣ 512*f := by
  have a : y^9 ∣ f.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h0
  have b : (y+1)^9 ∣ f.natAbs := by
    have hh : (((y+1:ℕ):ℤ))^9 ∣ f := by push_cast; exact h1
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  have c : (y+2)^9 ∣ f.natAbs := by
    have hh : (((y+2:ℕ):ℤ))^9 ∣ f := by push_cast; exact h2
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  have hcop := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right y)
  have ab : (y*(y+1))^9 ∣ f.natAbs := by
    rw [mul_pow]
    exact (hcop.pow 9 9).mul_dvd_of_dvd_of_dvd a b
  have hg : Nat.gcd (y*(y+1)) (y+2) ∣ 2 := by
    have H := Nat.gcd_dvd_left (y*(y+1)) (y+2)
    have H' := Nat.gcd_dvd_right (y*(y+1)) (y+2)
    have K := dvd_add H H'
    rw [show y*(y+1)+(y+2) = y*(y+2)+2 by ring] at K
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right H' y)).mp K
  have hh : (y*(y+1)*(y+2))^9 ∣ 512*f.natAbs := by
    rw [mul_pow,←Nat.gcd_mul_lcm]
    exact mul_dvd_mul ((gcdNinth93 (by positivity) (by positivity)).trans (pow_dvd_pow_of_dvd hg 9))
      (Nat.lcm_dvd ab c)
  have he : (((y*(y+1)*(y+2):ℕ):ℤ))^9 ∣ 512*f := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul]; exact hh
  push_cast at he
  exact he

end Stage93
#print axioms Stage93.join93
