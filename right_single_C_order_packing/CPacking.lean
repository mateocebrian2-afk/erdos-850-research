import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ExternalFiveCOrderPacking

-- Additive notation for the unit group modulo C^m.
theorem determinant_annihilator {G : Type*} [AddCommGroup G]
    (s t : G) (i j k l : ℤ)
    (hp : i • s+j • t=0) (hq : k • s+l • t=0) :
    (i*l-j*k) • s=0 ∧ (i*l-j*k) • t=0 := by
  have h1 : (i*l) • s+(j*l) • t=0 := by
    simpa only [smul_add, smul_smul, smul_zero, mul_comm l i, mul_comm l j]
      using congrArg (fun z : G => l • z) hp
  have h2 : (j*k) • s+(j*l) • t=0 := by
    simpa only [smul_add,smul_smul,smul_zero]
      using congrArg (fun z : G => j • z) hq
  have h3 : (i*k) • s+(j*k) • t=0 := by
    simpa only [smul_add,smul_smul,smul_zero,mul_comm k i,mul_comm k j]
      using congrArg (fun z : G => k • z) hp
  have h4 : (i*k) • s+(i*l) • t=0 := by
    simpa only [smul_add,smul_smul,smul_zero]
      using congrArg (fun z : G => i • z) hq
  have hs : (i*l) • s=(j*k) • s := add_right_cancel (h1.trans h2.symm)
  have ht : (i*l) • t=(j*k) • t := add_left_cancel (h4.trans h3.symm)
  constructor
  · rw [sub_smul,hs,sub_self]
  · rw [sub_smul,ht,sub_self]

theorem remove_prime_kernel {L Delta C K e : ℕ}
    (hL : L∣Delta) (hc : Nat.Coprime C Delta)
    (hphi : L∣C^e*K) : L∣K := by
  have hcl := Nat.Coprime.coprime_dvd_right hL hc
  exact (hcl.pow_left e).symm.dvd_of_dvd_mul_left hphi

theorem auxiliary_order_dvd {L N J K : ℕ}
    (hL : L∣N*J) (hK : L∣K) :
    L∣Nat.gcd N K*J := by
  exact dvd_trans (Nat.dvd_gcd hL hK)
    (dvd_trans (Nat.gcd_mul_left_dvd_mul_gcd K N J)
      (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left J K)))

theorem auxiliary_order_bound {L N J K : ℕ}
    (hL : L∣N*J) (hK : L∣K) (hpos : 0<Nat.gcd N K*J) :
    L≤Nat.gcd N K*J :=
  Nat.le_of_dvd hpos (auxiliary_order_dvd hL hK)

theorem auxiliary_packing {W S T L J D : ℝ}
    (hS : 0<S) (hT : 0<T)
    (hpack : W^2<9*L*S*T) (hL : L≤J*D) :
    W^2<9*J*D*S*T := by
  have h1 := mul_le_mul_of_nonneg_right hL (show 0≤9*S*T by positivity)
  nlinarith

-- Combine packing modulo C^m with the order product modulo r.
theorem C_log_bound {m Lc S T J D g E R h : ℝ}
    (hc : 0<Lc) (hJ : 0<J) (hD : 0<D) (hg : 0<g) (hh : 0<h)
    (hpack : (m*Lc)^2<9*J*D*S*T)
    (hST : S*T≤g*E)
    (hE : E<20000000000000*R*h)
    (hR : R<400000000000*Lc*h) :
    m^2*Lc<72000000000000000000000000*g*D*J*h^2 := by
  have h1 := mul_le_mul_of_nonneg_left hST (show 0≤9*J*D by positivity)
  have h2 := mul_lt_mul_of_pos_left hE (show 0<9*J*D*g by positivity)
  have h3 := mul_lt_mul_of_pos_left hR (show 0<180000000000000*J*D*g*h by positivity)
  have hp : Lc*(m^2*Lc)<Lc*(72000000000000000000000000*g*D*J*h^2) := by
    nlinarith
  exact (mul_lt_mul_left hc).mp hp

theorem mu_C_bound {m Lc g D J mu h : ℝ}
    (hg : 0<g) (hD : 0<D) (hh : 0<h) (hmu : 0<mu)
    (hJ : J<108000000000000*mu*h)
    (hC : m^2*Lc<72000000000000000000000000*g*D*J*h^2) :
    m^2*Lc<8*(10:ℝ)^39*g*D*mu*h^3 := by
  have h1 := mul_lt_mul_of_pos_left hJ
    (show 0<72000000000000000000000000*g*D*h^2 by positivity)
  have h2 : 0<g*D*mu*h^3 := by positivity
  norm_num
  nlinarith

-- Explicit bound using positive min(d,f) and g=D=1.
theorem mu_height {H C mu h m : ℝ}
    (hm : 1≤m) (hc : 0<C) (hmu : 0<mu) (hh : 0<h)
    (hC : m^2*C<8*(10:ℝ)^39*mu*h^3)
    (hH : H<1200000000000000000000000*mu*C*h^2) :
    H<(10:ℝ)^64*mu^2*h^5 := by
  have hm2 : 1≤m^2 := by nlinarith
  have h0 := mul_le_mul_of_nonneg_right hm2 hc.le
  have h1 : C<8*(10:ℝ)^39*mu*h^3 := by linarith
  have h2 := mul_lt_mul_of_pos_left h1
    (show 0<1200000000000000000000000*mu*h^2 by positivity)
  have hp : 0<mu^2*h^5 := by positivity
  norm_num
  nlinarith

theorem mu_cutoff {H u S y h : ℝ}
    (hu : 0<u) (hS : 1≤S) (hy : 1≤y) (hh : 0<h)
    (heq : H=(10:ℝ)^76*u^2*S^5*y^5)
    (hlog : h<185*S+5*(y-1))
    (hH : H<(10:ℝ)^64*u^2*h^5) : False := by
  have hle : h≤185*S*y := by
    nlinarith [mul_nonneg (show 0≤185*S-5 by linarith)
      (show 0≤y-1 by linarith)]
  have hp : h^5≤(185*S*y)^5 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0≤(10:ℝ)^64*u^2 by positivity)
  have hpos : 0<u^2*S^5*y^5 := by positivity
  have hconst : (10:ℝ)^64*185^5<(10:ℝ)^76 := by norm_num
  have hstrict := mul_lt_mul_of_pos_right hconst hpos
  have hk : H<H := calc
    H < (10:ℝ)^64*u^2*h^5 := hH
    _ ≤ (10:ℝ)^64*u^2*(185*S*y)^5 := hm
    _ = ((10:ℝ)^64*185^5)*(u^2*S^5*y^5) := by ring
    _ < (10:ℝ)^76*(u^2*S^5*y^5) := hstrict
    _ = H := by rw [heq]; ring
  exact (lt_irrefl H) hk

theorem a_height {H C a h m J : ℝ}
    (hm : 1≤m) (hc : 0<C) (ha : 1≤a) (hh : 1≤h)
    (hJ : J<36*a+18000000000000*h)
    (hC : m^2*C<72000000000000000000000000*J*h^2)
    (hH : H<1400000000000*a*C*h) :
    H<2*(10:ℝ)^51*a^2*h^4 := by
  have hm2 : 1≤m^2 := by nlinarith
  have h0 := mul_le_mul_of_nonneg_right hm2 hc.le
  have hj : J<19000000000000*a*h := by
    nlinarith [mul_nonneg (show 0≤a-1 by linarith)
      (show 0≤h-1 by linarith)]
  have h1 := mul_lt_mul_of_pos_left hj
    (show 0<72000000000000000000000000*h^2 by positivity)
  have hp : 0<a*h^3 := by positivity
  have h2 : C<14*(10:ℝ)^38*a*h^3 := by
    norm_num
    nlinarith
  have h3 := mul_lt_mul_of_pos_left h2 (show 0<1400000000000*a*h by positivity)
  have hp2 : 0<a^2*h^4 := by positivity
  norm_num
  nlinarith

theorem a_cutoff_constant : 2*(10:ℕ)^51*151^4<10^62 := by norm_num
theorem mu_v_constant : 8*(10:ℕ)^51*185^4<3^128 := by norm_num

theorem b_from_v {b v : ℕ} (hb : 1≤b)
    (hdiv : 3^(b-1)≤v) (hv : v<3^128) : b≤128 := by
  by_contra hn
  have hle : 128≤b-1 := by omega
  have hp : 3^128≤3^(b-1) := by gcongr <;> norm_num
  omega

theorem odd_b_bound {b : ℕ} (h : b≤128) (ho : b%2=1) : b≤127 := by omega

#print axioms determinant_annihilator
#print axioms remove_prime_kernel
#print axioms auxiliary_order_dvd
#print axioms auxiliary_order_bound
#print axioms auxiliary_packing
#print axioms C_log_bound
#print axioms mu_C_bound
#print axioms mu_height
#print axioms mu_cutoff
#print axioms a_height
#print axioms a_cutoff_constant
#print axioms mu_v_constant
#print axioms b_from_v
#print axioms odd_b_bound
end ExternalFiveCOrderPacking
