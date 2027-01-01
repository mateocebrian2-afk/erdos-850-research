import SwapBound78
import Sign75
import SquareGap70
import Extremos21

namespace Stage78
open Cubic850 Stage70 Stage75
set_option maxHeartbeats 1500000

theorem swapCore78 (p b c d u Y Z : ℕ)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hb : 0<b) (hd : 4*b≤d)
    (hu : 3≤u) (hu15 : u≤15) (ho : Odd u)
    (hZ : 1000001≤Z) (hZp : ¬p∣Z) (hY : (p:ℤ)^b ∣ (Y:ℤ)-1)
    (hE : Z^2*Y^u=1+2^c*p^d) :
    p^(8*b) ≤ 25000000 * Z^2 * max (Y^2) (Z^2) := by
  have he : (Z:ℤ)^2*(Y:ℤ)^u=1+2^c*(p:ℤ)^d := by exact_mod_cast hE
  have hP : (p:ℤ)^b ∣ (Y:ℤ)^u*1^2-1^2 := by
    have H := (Int.modEq_iff_dvd.mpr hY).pow u
    rw [one_pow] at H
    rw [one_pow,mul_one]
    exact Int.modEq_iff_dvd.mp H
  obtain ⟨eps,hes,hs⟩ := sign75 p b d c ((p:ℤ)^b) ((Y:ℤ)^u) 1 1 Z hp (by omega)
    (by omega) (by exact_mod_cast hp.not_dvd_one) (by exact_mod_cast hZp) (dvd_refl _) hP he
  rw [one_mul,mul_one] at hs
  let x := eps*(Z:ℤ)-1
  have hx : (p:ℤ)^b ∣ x := by
    unfold x
    rcases hes with rfl|rfl
    · simpa using hs
    · rw [show -1*(Z:ℤ)-1 = -((Z:ℤ) - -1) by ring]
      exact dvd_neg.mpr hs
  have he' : (1+x)^2 * (Y:ℤ)^u = 1+2^c*(p:ℤ)^d := by
    rw [show (1+x)^2=(Z:ℤ)^2 by unfold x; rcases hes with rfl|rfl <;> ring]
    exact he
  have K := swapDiv78 p b c d u x Y hp hpmin hb hd hu hu15 ho hx
    ((dvd_pow_self _ (by omega : b≠0)).trans hY) he'
  have hxsize : 1000000≤|x| ∧ |x|≤2*Z := by
    unfold x
    rcases hes with rfl|rfl
    · rw [one_mul,abs_of_nonneg (by omega : 0≤(Z:ℤ)-1)]; omega
    · rw [neg_one_mul,abs_of_nonpos (by omega : -(Z:ℤ)-1≤0)]; omega
  have Kne := swapNonzero78 u x Y (by omega) (by omega) hxsize.1
  have Kl := Int.le_of_dvd (abs_pos.mpr Kne) (show (p:ℤ)^(4*b) ∣ |swapDen78 u x * Y - swapNum78 u x| by
    rcases le_total 0 (swapDen78 u x * Y - swapNum78 u x) with h|h
    · rw [abs_of_nonneg h]; exact K
    · rw [abs_of_nonpos h]; exact dvd_neg.mpr K)
  have Ku := swapSize78 u x Y Z (by omega) (by omega) (by omega) (by omega) hxsize.2
  have H : p^(4*b) ≤ 5000*Z*max Y Z := by exact_mod_cast (Kl.trans Ku)
  have H' := Nat.pow_le_pow_left H 2
  rw [mul_pow,mul_pow,←pow_mul,show 4*b*2=8*b by ring] at H'
  have hemax : (max Y Z)^2 = max (Y^2) (Z^2) := by
    rcases le_total Y Z with h|h
    · rw [max_eq_right h,max_eq_right (Nat.pow_le_pow_left h _)]
    · rw [max_eq_left h,max_eq_left (Nat.pow_le_pow_left h _)]
  rw [hemax] at H'
  exact H'

/-- Reverse Padé obstruction. No proposed upper bound for 2^a, d, or t
    and no order multiplier assumptions are needed. -/
theorem padeSwap78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(8*b) ≤ 25000000 * (3^(t-u)) * max ((2^a*p^b+1)^2) (3^(t-u)) := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  have hd4 : 4*b≤d := (Nat.mul_le_mul_right b (show 4≤u+2 by omega)).trans hbd.le
  obtain ⟨hr1,_,_,_,_,hto,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [min_eq_left (by omega : b≤d),Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  have heven : Even (t-u) := by
    rcases hto with ⟨m,hm⟩
    rcases ho with ⟨n,hn⟩
    exact ⟨m-n,by omega⟩
  let i := (t-u)/2
  have hT : 3^(t-u)=(3^i)^2 := by
    rw [←pow_mul,show i*2=t-u by exact Nat.div_mul_cancel (even_iff_two_dvd.mp heven)]
  have hZ : 1000001≤3^i := by
    have Hp := Nat.pow_le_pow_right hp.pos (show 1≤b by omega)
    rw [pow_one] at Hp
    exact (show 1000001≤p by omega).trans (Hp.trans hhalf.le)
  have hZp : ¬p∣3^i := fun hh =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) (hp.dvd_of_dvd_pow hh)
  rw [hr1,pow_one] at hx
  have hE := shifted70 p q a b c d t u (by omega) hx hy
  rw [hT,show 1+p^b*2^a=2^a*p^b+1 by ring] at hE
  rw [hT]
  apply swapCore78 p b c d u _ _ hp hpmin hb hd4 hu hu15 ho hZ hZp _ hE
  push_cast
  rw [add_sub_cancel_right]
  exact dvd_mul_left _ _

end Stage78
#print axioms Stage78.swapCore78
#print axioms Stage78.padeSwap78
