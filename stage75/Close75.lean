import Gap75
import Height75
import Ternary75
import Extremos21

namespace Stage75
open Cubic850
set_option maxHeartbeats 1500000

/-- Under the original inverse Family850 hypotheses, a large prime
    forces the binary height strictly above the square root of p^b
    for each odd u from 3 to 15. -/
theorem inverse75 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(b/2)<2^a := by
  by_contra! hheight
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  have hb6 := Nat.le_of_dvd hb h6
  have hbd := (extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca).2.1
  obtain ⟨hr1,_,hcd,_,hd6,hto,ha5,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  rw [hr1,pow_one] at hx
  have hod : Odd d := Nat.odd_iff.mpr (by omega)
  have h3d : ¬3∣d := by omega
  have htern := ternary75 p q c d t u hp hpmin h11 hu hcd hod h3d hy
  have hw := height75 p q a b c d t u hp hpmin hq h11 hb6 hu hu15 hcd hod h3d hheight hx hy htern
  exact gap75 p q a b c d t u hp hpmin hb6 (by omega) hca (by omega)
    ⟨hu,hu15,ho⟩ hto hheight hbd hw.le hx hy

theorem heightSquare75 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^b < 2^(2*a) := by
  have H := Nat.pow_lt_pow_left (inverse75 h hpmin hca hu15) (by decide : (2:ℕ)≠0)
  have hd : 6∣b := h.2.2.2.2.2.2.1
  have h2 : b/2*2=b := Nat.div_mul_cancel (dvd_trans (by decide : 2∣6) hd)
  rw [←pow_mul,←pow_mul,h2,mul_comm a 2] at H
  exact H

end Stage75
#print axioms Stage75.inverse75
#print axioms Stage75.heightSquare75
