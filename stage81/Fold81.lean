import SmallRoot81
import Shift80

namespace Stage81
open Cubic850 Stage80 Real
set_option maxHeartbeats 2400000

/-- After reducing the exponent of the signed coordinate, its positive
    remaining power absorbs the entire factor 2^c. -/
private theorem foldedHeight81 {x z : ℤ} {u s p c d : ℕ}
    (hx : 0 < |x|) (hp : 0 < p) (hz : (2:ℤ)^c < |z|) (hs : 0 < s)
    (he : x^u*z^s=1+(2:ℤ)^c*p^d) :
    (u:ℝ)*Real.log (|x|:ℝ) ≤ d*Real.log p := by
  have he' : |x|^u*|z|^s=1+(2:ℤ)^c*p^d := by
    rw [←abs_pow,←abs_pow,←abs_mul,he,abs_of_pos (by positivity)]
  have h2 : (0:ℤ)<2^c := by positivity
  have h1 : (1:ℤ) ≤ |z| := by omega
  have hzs : (2:ℤ)^c < |z|^s := hz.trans_le (by
    simpa using pow_le_pow_right₀ h1 (show 1 ≤ s by omega))
  have hxp : |x|^u ≤ (p:ℤ)^d := by
    by_contra! hgt
    have H := mul_lt_mul_of_pos_right hgt (show 0 < |z|^s by positivity)
    have H' := mul_lt_mul_of_pos_left hzs (show (0:ℤ) < (p:ℤ)^d by positivity)
    rw [mul_comm _ ((2:ℤ)^c)] at H'
    omega
  have hx0 : (0:ℝ) < |(x:ℝ)| := by exact_mod_cast hx
  have H := Real.log_le_log (show (0:ℝ) < |(x:ℝ)|^u by positivity)
    (show |(x:ℝ)|^u ≤ (p:ℝ)^d by exact_mod_cast hxp)
  rwa [Real.log_pow,Real.log_pow] at H

/-- Fold the quotient of 2k by u into the first coordinate, leaving
    a nonzero residue s coprime to u. Both signed coordinates retain the
    principal residue and the required height bounds. -/
theorem fold81 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    {k : ℕ} (hk : 0<k) (hg : t-u=Nat.gcd (t-u) (p-1)*k)
    (hc : Nat.Coprime k u) :
    ∃ (s : ℕ) (x z : ℤ), s=(2*k)%u ∧ 0<s ∧ s<u ∧ Nat.Coprime s u ∧
      (p:ℤ)^b < |x| ∧ (p:ℤ)^b < |z| ∧ (p:ℤ)^b ∣ x-1 ∧ (p:ℤ)^b ∣ z-1 ∧
      x^u*z^s=1+(2:ℤ)^c*p^d ∧ (u:ℝ)*Real.log (|x|:ℝ) ≤ d*Real.log p ∧
      2*(k:ℝ)*Real.log (|z|:ℝ) ≤ t*Real.log 3 := by
  obtain ⟨z,hz,hz1,hE,hlog⟩ := smallRoot81 h hpmin hca hk hg
  have hshift := (shift80 h hpmin hca).2.2
  obtain ⟨hp,_,_,_,_,_,_,hb,_,_,hu,ho,_⟩ := h
  let s := (2*k)%u
  let j := (2*k)/u
  let X := 1+(2:ℤ)^a*p^b
  let x := X*z^j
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
    have H := (Int.modEq_iff_dvd.mpr hX1).mul ((Int.modEq_iff_dvd.mpr hz1).pow j)
    simpa [x] using H.dvd
  have he : x^u*z^s=1+(2:ℤ)^c*p^d := by
    have hj : j*u+s=2*k := by rw [mul_comm j u]; exact Nat.div_add_mod (2*k) u
    unfold x X
    rw [mul_pow,←pow_mul,mul_assoc,←pow_add,hj,hE]
  have hzs : (2:ℤ)^c < |z| := by
    have H : 2^c < p := by nlinarith
    have H' : p ≤ p^b := by simpa using Nat.pow_le_pow_right hp0 (show 1≤b by omega)
    exact lt_trans (by exact_mod_cast H.trans_le H') hz
  exact ⟨s,x,z,rfl,hs,Nat.mod_lt _ (by omega),hcop,hx,hz,hx1,hz1,he,
    foldedHeight81 (hpI.trans hx) hp0 hzs hs he,hlog⟩

end Stage81

#print axioms Stage81.fold81
