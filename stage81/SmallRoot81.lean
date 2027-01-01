import Main79

namespace Stage81
open Cubic850 Stage79 Real
set_option maxHeartbeats 2200000

/-- A square root of one modulo an odd prime power has a sign with
    residue one. This also fixes its absolute value over the integers. -/
private theorem chooseRoot81 {p b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (Z : ℕ) (hdiv : (p:ℤ)^b ∣ (Z:ℤ)^2-1) :
    ∃ z : ℤ, (p:ℤ)^b ∣ z-1 ∧ |z|=(Z:ℤ) ∧ z^2=(Z:ℤ)^2 := by
  have hpI := Nat.prime_iff_prime_int.mp hp
  rw [show (Z:ℤ)^2-1 = (Z-1:ℤ)*(Z+1) by ring] at hdiv
  by_cases hm : (p:ℤ) ∣ (Z-1:ℤ)
  · have hc : ¬ (p:ℤ) ∣ (Z+1:ℤ) := by
      intro hh
      have hh2 := dvd_sub hh hm
      rw [show (Z+1:ℤ)-(Z-1) = 2 by ring] at hh2
      exact (show ¬(p:ℤ) ∣ 2 by
        exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)) hh2
    exact ⟨Z,hpI.pow_dvd_of_dvd_mul_right b hc hdiv,abs_of_nonneg (Int.natCast_nonneg _),rfl⟩
  · have H := hpI.pow_dvd_of_dvd_mul_left b hm hdiv
    refine ⟨-(Z:ℤ),?_,by rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg _)],by ring⟩
    rw [show -(Z:ℤ)-1 = -((Z:ℤ)+1) by ring]
    exact dvd_neg.mpr H

/-- Use half of the common period. The
    multiplier k moves into the exponent in the exact equation. -/
theorem smallRoot81 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    {k : ℕ} (_hk : 0<k) (hg : t-u=Nat.gcd (t-u) (p-1)*k) :
    ∃ z : ℤ, (p:ℤ)^b < |z| ∧ (p:ℤ)^b ∣ z-1 ∧
      (1+(2:ℤ)^a*p^b)^u*z^(2*k) = 1+(2:ℤ)^c*p^d ∧
      2*(k:ℝ)*Real.log (|z|:ℝ) ≤ t*Real.log 3 := by
  have hdiv := (valuations79 h hpmin hca).2.2
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨hr1,_,hto,_⟩ := algebraic_reduction hp hq h5 h11 ha hc h6 hb
    (by omega) hr (by omega) hu ho hx hy
  let g := Nat.gcd (t-u) (p-1)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have he : 2 ∣ g := by
    have huodd := Nat.odd_iff.mp ho
    have htodd := Nat.odd_iff.mp hto
    have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact Nat.dvd_gcd (by omega) (by omega)
  have half := prime_half (b := b) hp h5 (show 3 ≤ g+1 by omega)
    (Nat.odd_iff.mpr (by omega)) (by simpa [g] using hdiv)
  rw [Nat.add_sub_cancel] at half
  let Z : ℕ := 3^(g/2)
  have hZ2 : Z^2=3^g := by unfold Z; rw [←pow_mul,Nat.div_mul_cancel he]
  have hD : (p:ℤ)^b ∣ (Z:ℤ)^2-1 := by
    have hz : 1 ≤ Z^2 := by unfold Z; exact Nat.succ_le_of_lt (by positivity)
    have H : p^b ∣ Z^2-1 := by rw [hZ2]; exact hdiv
    have HI : (↑(p^b):ℤ) ∣ ↑(Z^2-1 : ℕ) := by exact_mod_cast H
    rw [Nat.cast_sub hz,Nat.cast_one,Nat.cast_pow,Nat.cast_pow] at HI
    exact HI
  obtain ⟨z,hz,habs,hz2⟩ := chooseRoot81 hp h5 Z hD
  have hpow : z^(2*k) = (3:ℤ)^(t-u) := by
    rw [pow_mul,hz2,←Nat.cast_pow Z 2,hZ2,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,hg]
  have hX : 1+(2:ℤ)^a*p^b = 3*q := by
    rw [hr1,pow_one,add_comm] at hx
    exact_mod_cast hx
  have hY : (3:ℤ)^t*q^u = 1+2^c*(p:ℤ)^d := by
    rw [add_comm] at hy
    exact_mod_cast hy.symm
  refine ⟨z,?_,hz,?_,?_⟩
  · rw [habs]; exact_mod_cast half
  · rw [hpow,hX,mul_pow,mul_right_comm,←pow_add,Nat.add_sub_of_le (by omega : u≤t),hY]
  · have hh : |(z:ℝ)|^(2*k)=(3:ℝ)^(t-u) := by
      have H : (z:ℝ)^(2*k)=(3:ℝ)^(t-u) := by exact_mod_cast hpow
      rw [←abs_pow,H,abs_of_pos (by positivity)]
    have H := congrArg Real.log hh
    rw [Real.log_pow,Real.log_pow] at H
    push_cast at H
    rw [H]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t u)
      (Real.log_pos (by norm_num)).le

end Stage81

#print axioms Stage81.smallRoot81
