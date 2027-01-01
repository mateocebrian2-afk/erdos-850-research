import Main79

namespace Stage90
open Cubic850 Stage79 Real
set_option maxHeartbeats 2200000

/-- A square root of one modulo an odd prime power has a sign with
    residue one. This also fixes its absolute value over the integers. -/
private theorem chooseRoot90 {p b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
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

private theorem smThree90 {n : ℕ} (h : 3≤n) : 4*n<3^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

/-- Split the whole period at its midpoint. No restriction on the size of p. -/
theorem smRoot90 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c < a) :
    ∃ x z : ℤ, 1 ≤ |(x:ℝ)| ∧ 1 < |(z:ℝ)| ∧ (p:ℤ)^b ∣ x-1 ∧ (p:ℤ)^b ∣ z-1 ∧
      x^u*z^2 ≡ 1 [ZMOD (p:ℤ)^d] ∧ (u:ℝ)*log |(x:ℝ)| ≤ d*log p ∧
      2*log |(z:ℝ)| = ((t:ℝ)-u)*log 3 := by
  let x := 2^a*p^b+1
  let y : ℕ := 3^(t-u)
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨h2,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  obtain ⟨hr1,_,hto,_,_,_,_,_,_,_,_,_,hdiv,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [hr1,pow_one] at hx
  have he : x^u*y = 2^c*p^d+1 := by
    unfold x y
    rw [hx,mul_pow,hy,mul_comm _ (3^(t-u)),←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : u≤t)]
  have hy2 : 2^c<y := lt_of_le_of_lt h2 (smThree90 (by omega))
  have hx0 : 0<x := by unfold x; omega
  have hxpow : x^u≤p^d := by
    by_contra! hgt
    have H := Nat.mul_lt_mul_of_pos_left hgt (show 0<2^c by positivity)
    have H' := Nat.mul_lt_mul_of_pos_right hy2 (show 0<x^u by positivity)
    rw [mul_comm _ y] at he
    omega
  rw [min_eq_left (show b≤d by rw [add_mul] at hbd; omega),
      Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hdiv
  have heven : 2 ∣ t-u := by
    have := Nat.odd_iff.mp ho
    have := Nat.odd_iff.mp hto
    omega
  let Z : ℕ := 3^((t-u)/2)
  have hZ2 : Z^2=3^(t-u) := by unfold Z; rw [←pow_mul,Nat.div_mul_cancel heven]
  have hD : (p:ℤ)^b ∣ (Z:ℤ)^2-1 := by
    have hz : 1 ≤ Z^2 := by unfold Z; exact Nat.succ_le_of_lt (by positivity)
    have H : p^b ∣ Z^2-1 := by rw [hZ2]; exact hdiv
    have HI : (↑(p^b):ℤ) ∣ ↑(Z^2-1 : ℕ) := by exact_mod_cast H
    rw [Nat.cast_sub hz,Nat.cast_one,Nat.cast_pow,Nat.cast_pow] at HI
    exact HI
  obtain ⟨z,hz,habs,hz2⟩ := chooseRoot90 hp h5 Z hD
  have haz : |(z:ℝ)| = Z := by exact_mod_cast habs
  have hax : |((x:ℤ):ℝ)| = x := by push_cast;rw [abs_of_nonneg (by positivity)]
  refine ⟨x,z,?_,?_,?_,hz,?_,?_,?_⟩
  · rw [hax]; exact_mod_cast hx0
  · rw [haz]
    exact_mod_cast Nat.one_lt_pow (by omega : (t-u)/2 ≠ 0) (by decide : 1 < 3)
  · unfold x
    push_cast
    rw [add_sub_cancel_right]
    exact dvd_mul_left _ _
  · rw [hz2,←Nat.cast_pow Z 2,hZ2]
    have H : (x:ℤ)^u*(y:ℤ) = 2^c*(p:ℤ)^d+1 := by exact_mod_cast he
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [H,add_sub_cancel_right]
    exact dvd_mul_left _ _
  · rw [hax]
    have H := Real.log_le_log (show (0:ℝ)<(x:ℝ)^u by positivity)
      (show (x:ℝ)^u ≤ (p:ℝ)^d by exact_mod_cast hxpow)
    rwa [Real.log_pow,Real.log_pow] at H
  · have hh : (Z:ℝ)^2=(3:ℝ)^(t-u) := by exact_mod_cast hZ2
    have H := congrArg Real.log hh
    rw [Real.log_pow,Real.log_pow,Nat.cast_sub (by omega : u≤t)] at H
    push_cast at H
    rwa [haz]

end Stage90
#print axioms Stage90.smRoot90
