import Sign75
import SquareGap70
import Extremos21

namespace Stage78
open Cubic850 Stage70 Stage75
set_option maxHeartbeats 2200000

/-- All ten monomials of total degree at most three. On y³z²=1,
    s=yz gives y=s⁻² and z=s³. The resulting exponents 3j−2i
    are distinct. Interpolation gives an order-nine zero at s=1. -/
def triangleForm78 (y z : ℤ) : ℤ :=
  250250 + 61425*y - 4455*y^2 + 286*y^3 +
    57200*z - 154440*y*z - 185328*y^2*z +
    2145*z^2 - 27027*y*z^2 - 56*z^3

def triangleQ78 (s : ℤ) : ℤ :=
  56*s^6 + 504*s^5 + 2520*s^4 + 7095*s^3 + 8415*s^2 + 2574*s + 286

def triangleR78 (y z : ℤ) : ℤ :=
  56*y^12*z^13 + 56*y^9*z^11 - 2145*y^9*z^10 + 27027*y^7*z^8 +
    56*y^6*z^9 - 2145*y^6*z^8 - 57200*y^6*z^7 + 286*y^6*z^4 -
    185328*y^5*z^5 - 4455*y^5*z^4 + 61425*y^4*z^4 + 286*y^3*z^2 -
    4455*y^2*z^2 + 286

/-- The factorization on the curve is lifted to an integral polynomial identity. -/
theorem triangleIdentity78 (y z : ℤ) :
    (y*z)^6 * triangleForm78 y z =
    (y^3*z^2-1)*triangleR78 y z - (y*z-1)^9*triangleQ78 (y*z) := by
  unfold triangleForm78 triangleQ78 triangleR78
  ring

theorem triangleDiv78 {p b n : ℕ} {y z : ℤ} (hp : p.Prime) (hb : 0<b)
    (hy : (p:ℤ)^b ∣ y-1) (hz : (p:ℤ)^b ∣ z-1)
    (hn : n≤9*b) (he : (p:ℤ)^n ∣ y^3*z^2-1) :
    (p:ℤ)^n ∣ triangleForm78 y z := by
  have hs : (p:ℤ)^b ∣ y*z-1 := by
    rw [show y*z-1 = (y-1)*z+(z-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hy _) hz
  have hs9 : (p:ℤ)^(9*b) ∣ (y*z-1)^9 := by
    rw [Nat.mul_comm 9 b,pow_mul]
    exact pow_dvd_pow_of_dvd hs _
  have hpI := Nat.prime_iff_prime_int.mp hp
  have hnot : ¬ (p:ℤ) ∣ (y*z)^6 := by
    intro H
    have H' := hpI.dvd_of_dvd_pow H
    have hs' := (dvd_pow_self _ (by omega : b≠0)).trans hs
    have J := dvd_sub H' hs'
    rw [sub_sub_cancel] at J
    exact hpI.not_dvd_one J
  apply hpI.pow_dvd_of_dvd_mul_left _ hnot
  rw [triangleIdentity78]
  exact dvd_sub (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left ((pow_dvd_pow _ hn).trans hs9) _)

theorem triangleNonzero78 {y z : ℤ} (hy : 3 ∣ y) (hz : 3 ∣ z) :
    triangleForm78 y z ≠ 0 := by
  intro h
  have h3 : 3 ∣ triangleForm78 y z - 250250 := by
    obtain ⟨v,hv⟩ := hy
    obtain ⟨w,hw⟩ := hz
    unfold triangleForm78
    rw [hv,hw]
    refine ⟨61425*v - 4455*3*v^2 + 286*9*v^3 + 57200*w - 154440*3*v*w -
      185328*9*v^2*w + 2145*3*w^2 - 27027*9*v*w^2 - 56*9*w^3, ?_⟩
    ring
  rw [h] at h3
  omega

theorem triangleSize78 (y z M : ℤ) (hm : 1≤M) (hy : |y|≤M) (hz : |z|≤M) :
    |triangleForm78 y z| ≤ 742612*M^3 := by
  have H (i j : ℕ) (hij : i+j≤3) :
      -(M^3) ≤ y^i*z^j ∧ y^i*z^j ≤ M^3 := by
    apply abs_le.mp
    rw [abs_mul,abs_pow,abs_pow]
    have hm0 : 0≤M := by omega
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy i)
      (pow_le_pow_left₀ (abs_nonneg _) hz j) (by positivity) (by positivity)).trans
        (by rw [←pow_add]; exact pow_le_pow_right₀ hm hij)
  unfold triangleForm78
  rw [abs_le]
  constructor <;> linarith only [H 0 0 (by decide),H 1 0 (by decide),H 2 0 (by decide),
    H 3 0 (by decide),H 0 1 (by decide),H 1 1 (by decide),H 2 1 (by decide),
    H 0 2 (by decide),H 1 2 (by decide),H 0 3 (by decide)]

theorem triangleCore78 (p b c d Y Z : ℕ)
    (hp : p.Prime) (hp5 : 5≤p) (hb : 0<b) (hd : b≤d)
    (hZp : ¬p∣Z) (hY : (p:ℤ)^b ∣ (Y:ℤ)-1)
    (hy3 : 3 ∣ Y) (hz3 : 3 ∣ Z) (hZ : 1≤Z)
    (hE : Z^2*Y^3=1+2^c*p^d) :
    p^(min (9*b) d) ≤ 742612 * (max Y Z)^3 := by
  have he : (Z:ℤ)^2*(Y:ℤ)^3=1+2^c*(p:ℤ)^d := by exact_mod_cast hE
  have hP : (p:ℤ)^b ∣ (Y:ℤ)^3*1^2-1^2 := by
    have H := (Int.modEq_iff_dvd.mpr hY).pow 3
    rw [one_pow] at H
    rw [one_pow,mul_one]
    exact Int.modEq_iff_dvd.mp H
  obtain ⟨eps,hes,hs⟩ := sign75 p b d c ((p:ℤ)^b) ((Y:ℤ)^3) 1 1 Z hp (by omega)
    hd (by exact_mod_cast hp.not_dvd_one) (by exact_mod_cast hZp) (dvd_refl _) hP he
  rw [one_mul,mul_one] at hs
  let z := eps*(Z:ℤ)
  have hz : (p:ℤ)^b ∣ z-1 := by
    unfold z
    rcases hes with rfl|rfl
    · simpa using hs
    · rw [show -1*(Z:ℤ)-1 = -((Z:ℤ) - -1) by ring]
      exact dvd_neg.mpr hs
  have he' : (p:ℤ)^(min (9*b) d) ∣ (Y:ℤ)^3*z^2-1 := by
    rw [show z^2=(Z:ℤ)^2 by unfold z; rcases hes with rfl|rfl <;> ring,
      mul_comm ((Y:ℤ)^3),he,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (min_le_right _ _)) _
  have K := triangleDiv78 hp hb hY hz (min_le_left _ _) he'
  have hz' : (3:ℤ)∣z := dvd_mul_of_dvd_right (by exact_mod_cast hz3) _
  have Kne := triangleNonzero78 (by exact_mod_cast hy3 : (3:ℤ) ∣ (Y:ℤ)) hz'
  have Kl := Int.le_of_dvd (abs_pos.mpr Kne) ((dvd_abs _ _).mpr K)
  have hzabs : |z|=(Z:ℤ) := by
    unfold z
    rcases hes with rfl|rfl <;> simp
  have Ku := triangleSize78 Y z (max (Y:ℤ) (Z:ℤ)) (by omega)
    (by rw [abs_of_nonneg (by positivity)]; exact le_max_left _ _)
    (by rw [hzabs]; exact le_max_right _ _)
  exact_mod_cast (Kl.trans Ku)

/-- Joint cubic interpolation with the actual available precision.
    Neither an upper bound on the height nor a large-p assumption is used. -/
theorem triangleMin78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hu3 : u=3) (hd' : b≤d) :
    p^(min (9*b) d) ≤ 742612 * (max (2^a*p^b+1) (3^((t-u)/2)))^3 := by
  subst u
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨hr1,_,_,_,_,hto,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  have heven : Even (t-3) := by
    rcases hto with ⟨m,hm⟩
    exact ⟨m-1,by omega⟩
  let i := (t-3)/2
  have hT : 3^(t-3)=(3^i)^2 := by
    rw [←pow_mul,show i*2=t-3 by exact Nat.div_mul_cancel (even_iff_two_dvd.mp heven)]
  have hZp : ¬p∣3^i := fun hh =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) (hp.dvd_of_dvd_pow hh)
  rw [hr1,pow_one] at hx
  have hE := shifted70 p q a b c d t 3 (by omega) hx hy
  rw [hT,show 1+p^b*2^a=2^a*p^b+1 by ring] at hE
  have hY3 : 3 ∣ 2^a*p^b+1 := ⟨q,hx⟩
  have hZ3 : 3 ∣ 3^i := dvd_pow_self _ (by unfold i; omega)
  apply triangleCore78 p b c d _ _ hp h5 hb hd' hZp _ hY3 hZ3 (Nat.one_le_pow _ _ (by decide)) hE
  push_cast
  rw [add_sub_cancel_right]
  exact dvd_mul_left _ _

theorem triangle78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hu3 : u=3) (hd9 : 9*b≤d) :
    p^(9*b) ≤ 742612 * (max (2^a*p^b+1) (3^((t-u)/2)))^3 := by
  simpa only [min_eq_left hd9] using triangleMin78 h hu3 (by omega)

end Stage78
#print axioms Stage78.triangleIdentity78
#print axioms Stage78.triangleDiv78
#print axioms Stage78.triangleNonzero78
#print axioms Stage78.triangleSize78
#print axioms Stage78.triangleCore78
#print axioms Stage78.triangleMin78
#print axioms Stage78.triangle78
