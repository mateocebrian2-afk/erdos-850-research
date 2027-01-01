import Cubic82
import Normalized82
import Smooth82

namespace Stage82
open Cubic850 Stage80
set_option maxHeartbeats 2600000

/-- Without auxiliary field enumeration, the new bound leaves twenty
    candidates for the effective multiplier, and hence for k itself. -/
theorem twenty82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p) :
    ∃ k j : ℕ, t-3=Nat.gcd (t-3) (p-1)*k ∧
      Nat.gcd (t-3) (p-1)=2*halfOrder82 p*j ∧
      k ∈ Stage81.choices81 29 ∧ k*j ∈ Stage81.choices81 29 := by
  obtain ⟨k,j,hk,hj,hg,hh,hc,hb⟩ := sharp82 h hpmin hca hm
  have mem (n : ℕ) (hn : 0<n) (hn' : n≤29) (hcop : Nat.Coprime n 3) :
      n ∈ Stage81.choices81 29 := by
    refine List.mem_filter.mpr ⟨?_,decide_eq_true hcop⟩
    exact List.mem_map.mpr ⟨n-1,List.mem_range.mpr (by omega),by omega⟩
  exact ⟨k,j,hg,hh,mem k hk ((Nat.le_mul_of_pos_right _ hj).trans hb)
    (Nat.Coprime.of_dvd_left (dvd_mul_right k j) hc),mem _ (Nat.mul_pos hk hj) hb hc⟩

/-- Small prime factors are tested on the full product k*j. -/
theorem minimum82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p)
    (hs : screen82) :
    a%6=1 ∧ c=3 ∧ p%3=1 ∧ (t-3)%1680=1678 ∧
    t-3=Nat.gcd (t-3) (p-1) ∧ t-3=2*halfOrder82 p ∧
    t-3 ∣ p-1 ∧ (t-3)/Nat.gcd (t-3) (p-1)=1 := by
  obtain ⟨k,j,hk,hj,hg,hh,_,hb⟩ := sharp82 h hpmin hca hm
  obtain ⟨ha,ht,hl⟩ := periodFilter82 h hpmin hs
  obtain ⟨hc,hp⟩ := cThree82 h hca ht
  have hdiv : 2*(k*j) ∣ t-3 := ⟨halfOrder82 p,by rw [hg,hh]; ring⟩
  have one := smooth82 ht hl hdiv (Nat.mul_pos hk hj) (by omega)
  have hkle := Nat.le_mul_of_pos_right k hj
  have hjle := Nat.le_mul_of_pos_left j hk
  rw [show k=1 by omega] at hg
  rw [show j=1 by omega] at hh
  rw [mul_one] at hg hh
  have hdt := Nat.gcd_dvd_right (t-3) (p-1)
  rw [←hg] at hdt
  refine ⟨ha,hc,hp,(baseResidues82 h hpmin hs).2.1,hg,hg.trans hh,hdt,?_⟩
  rw [←hg,Nat.div_self (by omega)]

/-- The arithmetic filter also determines a residue of the original
    binary exponent, independent of the analytic range. -/
theorem binary82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hs : screen82) :
    c=3 ∧ a%12=1 ∧ (a/6*d)%210=2 := by
  obtain ⟨ha,ht,hR,_⟩ := baseResidues82 h hpmin hs
  have hc := (cThree82 h hca (by omega)).1
  unfold residue82 at hR
  rw [Nat.mod_mod_of_dvd _ (show 210 ∣ 332640/6 by decide)] at hR
  have hprod : (a/6*d)%210=2 := by omega
  have hd : Odd d := by
    obtain ⟨hp,hq,h5,h11,ha',hc',h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := h
    exact (algebraic_reduction hp hq h5 h11 ha' hc' h6 hb
      (by omega) hr (by omega) hu ho hx hy).2.1
  have he : Even (a/6*d) := Nat.even_iff.mpr (by omega)
  have he' := Nat.even_iff.mp ((Nat.even_mul.mp he).resolve_right (Nat.not_even_iff_odd.mpr hd))
  exact ⟨hc,by omega,hprod⟩

end Stage82
#print axioms Stage82.twenty82
#print axioms Stage82.minimum82
#print axioms Stage82.binary82
