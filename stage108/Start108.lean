import Isolate108
import SmallThree108

/-! Initializing the endpoint lifting recurrence from the multiplicative relation. -/
namespace Stage108
set_option maxHeartbeats 2000000

theorem firstLift108 {M Z a : ℕ} (hm : 1≤M) (h3 : M%3=1) (hz : 3≤Z)
    (hs : ∀ p : ℕ, p.Prime → p∣M → p∣Z)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2)
    (ha : M∣a) : M∣Z := by
  have hc : M.Coprime (Z-3) := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpd
    have hh := Nat.dvd_sub (hs p hp hpm) hpd
    rw [show Z-(Z-3)=3 by omega] at hh
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hh
    subst p
    omega
  apply hc.dvd_of_dvd_mul_right
  have ht : (3*M-1)^2+6*M=9*M^2+1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 3*(1+k)-1=2+3*k by omega];ring
  have he : Z*(Z-3)+M*(12+(9*M+6)*Z+9*M*Z^2)=4*a+M*(6*Z^2) := by
    linarith only [h,congrArg (· * Z^2) ht,congrArg (Z * ·) (Nat.sub_add_cancel hz)]
  apply (Nat.dvd_add_left (dvd_mul_right M (12+(9*M+6)*Z+9*M*Z^2))).mp
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_right _ _)

theorem secondLift108 {M Z a : ℕ} (hm : 4≤M) (h3 : M%3=1) (hz : M∣Z)
    (hZ : 3∣Z+1)
    (h : 4*a+3*Z=12*M+(9*M^2+6*M)*Z+(3*M-1)^2*Z^2)
    (ha : M^2∣a) : M^2<Z := by
  have hm3 : M.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  obtain ⟨v,hv⟩ := hz
  have he : 4*a+M*(3*v)=M*12+M^2*((9*M+6)*v+(3*M-1)^2*v^2) := by
    rw [hv] at h
    linarith only [h]
  have hh : M*12 ≡ M*(3*v) [MOD M^2] := by
    have h1 := (dvd_mul_of_dvd_right ha 4).modEq_zero_nat.add_right (M*(3*v))
    rw [zero_add,he] at h1
    have h2 := (dvd_mul_right (M^2) ((9*M+6)*v+(3*M-1)^2*v^2)).modEq_zero_nat.add_left (M*12)
    rw [add_zero] at h2
    exact h2.symm.trans h1
  have h4 : 4 ≡ v [MOD M] := by
    rw [pow_two] at hh
    have hh' := Nat.ModEq.mul_left_cancel' (by omega : M≠0) hh
    exact Nat.ModEq.cancel_left_of_coprime hm3.gcd_eq_one (show 3*4 ≡ 3*v [MOD M] from hh')
  have hv4 : v≠4 := by
    intro h'
    rw [h'] at hv
    omega
  have hv' : 4<v := by
    by_contra! hle
    have hv3 : v%3=2 := by rw [Nat.dvd_iff_mod_eq_zero,hv,Nat.add_mod,Nat.mul_mod,h3,one_mul] at hZ;omega
    by_cases h5 : 4<M
    · exact hv4 (h4.eq_of_lt_of_lt h5 (by omega)).symm
    rw [show M=4 by omega,show v=2 by omega] at h4
    exact (by decide : ¬4 ≡ 2 [MOD 4]) h4
  have := h4.add_le_of_lt hv'
  rw [hv,pow_two]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
end Stage108
