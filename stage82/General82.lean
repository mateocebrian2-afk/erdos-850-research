import SmallRoot81
import Fold81

/- Generalization of SmallRoot81 and Fold81 to every admissible period.
   Reuse both sign selection and the folded height bound from Stage 81. -/
namespace Stage82
open Cubic850 Stage79 Stage80 Stage81 Real
open private chooseRoot81 from SmallRoot81
open private foldedHeight81 from Fold81
set_option maxHeartbeats 2400000

/-- Use any period 2j for which the full prime power divides 9^j−1. -/
theorem smallRoot82 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (_hpmin : 970000000000000<p) (_hca : c<a)
    {k : ℕ} (_hk : 0<k) (j : ℕ) (hg : t-u=2*j*k)
    (hdiv : p^b ∣ 9^j-1) (hhalf : p^b<3^j) :
    ∃ z : ℤ, (p:ℤ)^b < |z| ∧ (p:ℤ)^b ∣ z-1 ∧
      (1+(2:ℤ)^a*p^b)^u*z^(2*k) = 1+(2:ℤ)^c*p^d ∧
      2*(k:ℝ)*Real.log (|z|:ℝ) ≤ t*Real.log 3 := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨hr1,_⟩ := algebraic_reduction hp hq h5 h11 ha hc h6 hb
    (by omega) hr (by omega) hu ho hx hy
  let Z : ℕ := 3^j
  have hZ2 : Z^2=3^(2*j) := by unfold Z; rw [←pow_mul,Nat.mul_comm j 2]
  have hZ9 : Z^2=9^j := by rw [hZ2,pow_mul,show (3:ℕ)^2=9 by decide]
  have hD : (p:ℤ)^b ∣ (Z:ℤ)^2-1 := by
    have hz : 1 ≤ Z^2 := by unfold Z; exact Nat.succ_le_of_lt (by positivity)
    have H : p^b ∣ Z^2-1 := by rw [hZ9]; exact hdiv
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
  · rw [habs]; exact_mod_cast hhalf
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

/-- Fold the quotient of 2k by u into the first coordinate, leaving
    a nonzero residue s coprime to u. Both signed coordinates retain the
    principal residue and the required height bounds. -/
theorem fold82 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    {k : ℕ} (hk : 0<k) (j : ℕ) (hg : t-u=2*j*k)
    (hdiv : p^b ∣ 9^j-1) (hhalf : p^b<3^j)
    (hc : Nat.Coprime k u) :
    ∃ (s : ℕ) (x z : ℤ), s=(2*k)%u ∧ 0<s ∧ s<u ∧ Nat.Coprime s u ∧
      (p:ℤ)^b < |x| ∧ (p:ℤ)^b < |z| ∧ (p:ℤ)^b ∣ x-1 ∧ (p:ℤ)^b ∣ z-1 ∧
      x^u*z^s=1+(2:ℤ)^c*p^d ∧ (u:ℝ)*Real.log (|x|:ℝ) ≤ d*Real.log p ∧
      2*(k:ℝ)*Real.log (|z|:ℝ) ≤ t*Real.log 3 := by
  obtain ⟨z,hz,hz1,hE,hlog⟩ := smallRoot82 h hpmin hca hk j hg hdiv hhalf
  have hshift := (shift80 h hpmin hca).2.2
  obtain ⟨hp,_,_,_,_,_,_,hb,_,_,hu,ho,_⟩ := h
  let s := (2*k)%u
  let v := (2*k)/u
  let X := 1+(2:ℤ)^a*p^b
  let x := X*z^v
  have hcop : Nat.Coprime s u := by
    unfold s Nat.Coprime
    rw [←Nat.gcd_rec u (2*k)]
    exact ((Nat.coprime_two_left.mpr ho).mul_left hc).symm
  have hs : 0<s := by
    by_contra! hs'
    rw [show s=0 by omega, Nat.coprime_zero_left] at hcop
    omega
  have hp0 := hp.pos
  have hpI : (0:ℤ) < (p:ℤ)^b := by positivity
  have hX : (p:ℤ)^b < X := by
    have H := mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by decide : (1:ℤ)≤2) (n:=a)) hpI.le
    unfold X
    rw [one_mul] at H
    omega
  have hX0 : 0 < X := hpI.trans hX
  have hx : (p:ℤ)^b < |x| := by
    unfold x
    rw [abs_mul,abs_pow,abs_of_pos hX0]
    exact hX.trans_le (le_mul_of_one_le_right hX0.le (one_le_pow₀ (by omega)))
  have hx1 : (p:ℤ)^b ∣ x-1 := by
    have hX1 : (p:ℤ)^b ∣ X-1 := by
      unfold X
      rw [add_sub_cancel_left]
      exact dvd_mul_left _ _
    have H := (Int.modEq_iff_dvd.mpr hX1).mul ((Int.modEq_iff_dvd.mpr hz1).pow v)
    simpa [x] using H.dvd
  have he : x^u*z^s=1+(2:ℤ)^c*p^d := by
    have hj : v*u+s=2*k := by rw [mul_comm v u]; exact Nat.div_add_mod (2*k) u
    unfold x X
    rw [mul_pow,←pow_mul,mul_assoc,←pow_add,hj,hE]
  have hzs : (2:ℤ)^c < |z| := by
    have H : 2^c < p := by nlinarith
    have H' : p ≤ p^b := by simpa using Nat.pow_le_pow_right hp0 (show 1≤b by omega)
    exact lt_trans (by exact_mod_cast H.trans_le H') hz
  exact ⟨s,x,z,rfl,hs,Nat.mod_lt _ (by omega),hcop,hx,hz,hx1,hz1,he,
    foldedHeight81 (hpI.trans hx) hp0 hzs hs he,hlog⟩

end Stage82

#print axioms Stage82.smallRoot82
#print axioms Stage82.fold82
