import Exception84
import Primitive84
import Reach84

namespace Stage84
open Cubic850
set_option maxHeartbeats 1400000

/-- Arithmetic transfer of the projective search. No bound on m or d.
    Only the part of m/gcd(m,d) supported by the period is tested. -/
theorem transfer84 {p q a c d t m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (havoid : p ∉ primes84) (hqmin : 500000<q)
    (ht : 3≤t) (hm : 0<m) (hd : 0<d) (ha : a%6=1 ∨ a%6=5)
    (hodd : d%2=1) (hd3 : d%3≠0)
    (hu : (t-3)%2=0) (hu3 : (t-3)%3≠0) (hu8 : (t-3)%8≠6)
    (hfour : (t-3)%8≠4 ∨ (t-3)%32=4 ∨ (a%6=5 ∧ (t-3)%32=12))
    (hx : 2^a*p^(6*m)+1 = 3*q) (hy : 2^c*p^d+1 = 3^t*q^3)
    (hs : Check84) : 100 < Nat.gcd (m / Nat.gcd m d) 221760 := by
  by_contra! hsmall
  obtain ⟨D,D0,B0,hlist,hcross,hD,hB,hdiv⟩ := primitive84 hm hd hodd hd3
  have hD' := hD.of_dvd (by decide : 221760 ∣ 887040)
  have hg : Nat.gcd B0 221760 ≤ 100 := by
    have hh : Nat.gcd B0 221760 ∣ Nat.gcd B0 887040 :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (by decide))
    have hg' := Nat.dvd_gcd (hh.trans hdiv) (Nat.gcd_dvd_right B0 221760)
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by decide)) hg').trans hsmall
  let R := c*B0+221759*(a/6*D)
  have hR : R+(a/6)*D ≡ c*B0 [MOD 221760] := by
    unfold R
    rw [add_assoc, ←Nat.succ_mul, add_comm]
    exact Nat.ModEq.self_mul_add
  have H := goodWithout84 hp hq havoid hqmin hx hy ht hm hd hcross hD'
    (Nat.ModEq.refl B0) hR
  apply noBad84 (B:=B0) (R:=R) (U:=(t-3)%1330560) _ ha hlist hs
  exact ⟨hg,hB,by omega,by omega,by omega,by omega,H⟩

end Stage84
#print axioms Stage84.transfer84
