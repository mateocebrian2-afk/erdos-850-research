import Cube83
import OrderLift83

namespace Stage83
open Polynomial
set_option maxHeartbeats 1300000

/-- If the shift were trivial modulo p^7, its cubic companion would
    also be 1 modulo p^7. Cancelling p^6 leaves p dividing 3 times
    a power of 2. This obstruction uses no order or parity hypothesis. -/
theorem notSeventh83 {p a d T : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hd : 6<d) (he : 3^T*(1+2^a*p^6)^3 = 8*p^d+1) :
    ¬ p^7 ∣ 3^T-1 := by
  intro h7
  have ht : 1 ≡ 3^T [MOD p^7] :=
    (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : (1:ℕ)≤3))).mpr h7
  have hr : 1 ≡ 8*p^d+1 [MOD p^7] := by
    rw [Nat.modEq_iff_dvd' (by omega : 1≤8*p^d+1),Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hd) _
  have hx : 1 ≡ (1+2^a*p^6)^3 [MOD p^7] := by
    rw [←he] at hr
    simpa only [one_mul] using hr.trans (ht.symm.mul_right ((1+2^a*p^6)^3))
  let x := 2^a*p^6
  have hbin : (1+2^a*p^6)^3 = 1+p^6*(2^a*(3+x*(3+x))) := by
    unfold x
    ring
  rw [hbin,Nat.modEq_iff_dvd' (Nat.le_add_right 1 _),Nat.add_sub_cancel_left,
      show p^7=p^6*p from pow_succ _ _,Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 6)] at hx
  have hp2 : ¬ p∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hc : p∣3+x*(3+x) :=
    (hp.dvd_mul.mp hx).resolve_left (fun h => hp2 (hp.dvd_of_dvd_pow h))
  have hpx : p∣x := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 6≠0)) _
  have hp3 : p∣3 := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpx (3+x))).mpr hc
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) hp3

/-- The equation alone forces the exact valuation at p. -/
theorem exact83 {p a d T : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hd : 6<d)
    (ht : 0<T) (he : 3^T*(1+2^a*p^6)^3 = 8*p^d+1) :
    padicValNat p (3^T-1) = 6 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hne : 3^T-1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.one_lt_pow ht.ne' (by decide : (1:ℕ)<3))
  have h6 := cubePeriod83 hd.le he
  have h7 := notSeventh83 hp hp5 hd he
  rw [padicValNat_dvd_iff_le hne] at h6 h7
  omega

/-- At the least period the valuation is concentrated in the
    corresponding cyclotomic factor and determines the order at
    every positive power of p. -/
theorem exactLift83 {p a d T : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hd : 6<d)
    (ht : 0<T) (he : 3^T*(1+2^a*p^6)^3 = 8*p^d+1)
    (ho : T = orderOf (3:ZMod p)) :
    (∀ n : ℕ, 0<n → orderOf (3:ZMod (p^n)) = T*p^(n-6)) ∧
    p^6 ∣ ((cyclotomic T ℤ).eval 3).natAbs ∧
    padicValNat p ((cyclotomic T ℤ).eval 3).natAbs = 6 := by
  have hv := exact83 hp hp5 hd ht he
  exact ⟨ordLift83 hp hp5 ht ho hv, cycloLift83 hp ht ho hv⟩

end Stage83

#print axioms Stage83.notSeventh83
#print axioms Stage83.exact83
#print axioms Stage83.exactLift83
