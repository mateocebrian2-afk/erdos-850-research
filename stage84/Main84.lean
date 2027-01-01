import Aux84
import Full83
import FourShift84
import Transfer84

namespace Stage84
open Cubic850 Stage83
set_option maxHeartbeats 1800000

private theorem primeToSix84 {n : ℕ} (hodd : Odd n) (h3 : ¬3∣n) : n.Coprime 6 :=
  (Nat.coprime_two_right.mpr hodd).mul_right
    ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3).symm

/-- Only the two explicit finite checks are inputs. Small exponents and
    exceptional characteristics are dealt with inside the proof. -/
theorem ofChecks84 {p q a c d t r m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hm : 0 < m) (hx : 2^a*p^(6*m)+1 = 3^r*q) (hy : 2^c*p^d+1 = 3^t*q^3)
    (haux : primes84.all auxOK84 = true) (hs : Check84) :
    100 < Nat.gcd (m / Nat.gcd m d) 221760 := by
  have hb : 6 ∣ 6*m := dvd_mul_right _ _
  have hb0 : 0 < 6*m := by omega
  obtain ⟨hr1,hod,hot,hcop,ha5,hao,h3a,hq17,_,_,hgap,h3d,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht (by decide) (by decide) hx hy
  have ht6 : 6<t := by omega
  have hres : (t-3)%8 ≠ 6 ∧ ((t-3)%8≠4 ∨ (t-3)%32=4 ∨ (a%6=5 ∧ (t-3)%32=12)) := by
    by_cases hd5 : 5≤d
    · have H : (p,q,a,6*m,c,d,t,3,r) ∈ Family850 :=
        ⟨hp,hq,h5,h11,ha,hc,hb,hb0,hd5,hr,by decide,by decide,ht6,hx,hy⟩
      refine ⟨noSixFull83 H,?_⟩
      by_cases h4 : (t-3)%8=4
      · have := fourShift84 H h4
        omega
      · exact Or.inl h4
    obtain ⟨_,_,_,_,_,_,_,_,hpow,hsmall,_⟩ :=
      positive_core hp hq h5 h11 ha hc hb hb0 hd hr (by decide) (by decide) ht6 hx hy
    have h8 : 8∣t-3 := (Nat.pow_dvd_pow 2 (show 3≤min a c-2 by
      have := hsmall (by omega)
      omega)).trans hpow
    omega
  obtain ⟨hne,hfour⟩ := hres
  have hd3 : ¬3∣d := fun he => by have := h3d he; omega
  have ht3 : ¬3∣t := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp hcop.symm
  have := Nat.odd_iff.mp hao
  have := Nat.odd_iff.mp hot
  have := Nat.odd_iff.mp hod
  rw [hr1,pow_one] at hx
  have havoid : p ∉ primes84 := noAuxOfEval84 (q:=q) (a:=a) (m:=m)
    (c:=c) (d:=d) (t:=t) ⟨hm,hd,by omega,hq,by omega,primeToSix84 hao h3a,
      primeToSix84 hod hd3,by omega,by omega,hne,hx,hy⟩ haux
  have hp7 : 7≤p := by
    have hnot5 : p≠5 := fun h => havoid (h ▸ (by decide : 5 ∈ primes84))
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hqmin : 500000<q := by
    have hl := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ha5)
      ((Nat.pow_le_pow_left hp7 6).trans (Nat.pow_le_pow_right hp.pos (show 6≤6*m by omega)))
    omega
  exact transfer84 hp hq havoid hqmin (by omega) hm hd (by omega)
    (by omega) (by omega) (by omega) (by omega) hne hfour hx hy hs

end Stage84
#print axioms Stage84.ofChecks84
