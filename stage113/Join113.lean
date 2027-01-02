import FiniteAlt112
import Main112

/-! Reconstruction at complementary partial moduli. Neither primality
nor a lower bound on the height of the step is required. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

theorem join113 {u d n L H Q z a b : ℕ}
    (hd : 0<d) (hcn : d.Coprime n)
    (en : n=d+u*H) (eq : Q=L+u*(n+d)*z)
    (ha : a∣n) (hb : b∣Q) (hab : a.Coprime b)
    (hsize : d^2*z≤a*b ∧ L*H<a*b) (hz : 0<z) :
    (d*Q ≡ u [MOD a] ∧ n^2*z ≡ 1 [MOD b]) ↔
      (d^2*z=L*H+1 ∧ n^2*z=Q*H+1) := by
  have hn : n ≡ 0 [MOD a] := ha.modEq_zero_nat
  have hq : Q ≡ 0 [MOD b] := hb.modEq_zero_nat
  have ht : d*Q+u*(L*H)=u*(d^2*z)+n*(L+u*d*z) := by
    rw [eq,en]
    ring
  have hs : n^2*z+L*H=d^2*z+Q*H := by rw [eq,en];ring
  have hv : d*Q+u*(L*H) ≡ u*(d^2*z) [MOD a] := by
    rw [ht]
    simpa only [zero_mul,add_zero] using (hn.mul_right (L+u*d*z)).add_left (u*(d^2*z))
  have hw : n^2*z+L*H ≡ d^2*z [MOD b] := by
    rw [hs]
    simpa only [zero_mul,add_zero] using (hq.mul_right H).add_left (d^2*z)
  constructor
  · rintro ⟨hl,hr⟩
    have hc : a.Coprime u := by
      apply Nat.coprime_of_dvd
      intro p hp hpa hpu
      have hpn := hpa.trans ha
      rw [en] at hpn
      have hpd := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpu H)).mp hpn
      exact hp.not_dvd_one (by simpa only [hcn.gcd_eq_one] using Nat.dvd_gcd hpd (hpa.trans ha))
    have h1 : d^2*z ≡ L*H+1 [MOD a] := by
      apply Nat.ModEq.cancel_left_of_coprime hc
      rw [mul_add,mul_one,add_comm (u*(L*H))]
      exact hv.symm.trans (hl.add_right _)
    have h2 : d^2*z ≡ L*H+1 [MOD b] := by
      rw [add_comm]
      exact hw.symm.trans (hr.add_right _)
    have h3 := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨h1,h2⟩
    have he : d^2*z=L*H+1 := by
      have hpos : 0<d^2*z := by positivity
      have hsub := Nat.ModEq.sub_right (a:=1) hpos (by omega) h3
      have := hsub.eq_of_lt_of_lt (by omega) (by omega)
      omega
    exact ⟨he,by omega⟩
  rintro ⟨h1,h2⟩
  constructor
  · rw [h1,mul_add,mul_one,add_comm (u*(L*H))] at hv
    exact Nat.ModEq.add_right_cancel' _ hv
  rw [h2,add_comm]
  simpa only [zero_mul,add_zero] using (hq.mul_right H).add_left 1

end Stage113
