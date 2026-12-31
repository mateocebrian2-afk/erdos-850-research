import InverseDyadic61
namespace Stage61
open Stage55
set_option maxHeartbeats 0

def invGood61 (A S u n j e : Nat) : Bool :=
  j.gcd (n.gcd A)==1 && j.gcd (n.gcd S)==1 &&
  e%(n.gcd 2)==0 && e.gcd (n.gcd u)==1 &&
  invBinaryAccept61 A S n j e

/-- The arithmetic filter is valid for inverse orientation from the
    exponent equations and the previously established primitive pairs.
    No unproved determinant divisibility 2Δ|q−1, no bound on u or B,
    and no descending-specific binary assumption appears. -/
theorem inverseGoodSound61 (p q a b C d t u A S n j : Nat)
    (hp : p%2=1) (hc : 3≤C) (hca : C<a) (htu : u≤t)
    (hab : a.Coprime b) (hcd : C.Coprime d) (htuco : t.Coprime u)
    (hAS : A.Coprime S)
    (hdy : 2^(C-2)∣t-u)
    (hrel : b*S%n=d*A%n) (hj : (j+S*a)%n=A*C%n)
    (hx : 2^a*p^b+1=3*q) (hy : 2^C*p^d+1=3^t*q^u) :
    invGood61 A S u n j ((t-u)%n)=true := by
  have hd := inverseDyadicExact61 p a b C d (t-u) u hp hc hca hdy
    (equationLink55 p q a b C d t u htu hx hy)
  have h2 : 2∣t-u := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1≤C-2 by omega)) hdy
  have h2' : ((t-u)%n)%(n.gcd 2)=0 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_right _ _) h2)]
  unfold invGood61
  simp [gcdJLeft55 A S a b C d n j hAS hab hrel hj,
    gcdJRight55 A S a b C d n j hAS hcd hrel hj,
    gcdERes55 (t-u) u n (gcdESub55 t u htu htuco),
    h2',invBinarySound61 A S n j (t-u) a C hc hd.1 hd.2 hj]

/-- Bennett's new restriction gcd(d,u)=1 transfers to a projective chart:
    since gcd(D,u)=1, the represented slope S is prime to gcd(u,M/A).
    The relation uses the *normalized* B,D, not the original b,d. -/
theorem slopeCoprimeU61 (B D A S M u : Nat)
    (hDu : D.Coprime u)
    (hrel : ((B/A)*S)%(M/A)=D%(M/A)) :
    S.gcd ((M/A).gcd u)=1 := by
  let g := S.gcd ((M/A).gcd u)
  have hS : g∣S := Nat.gcd_dvd_left _ _
  have hr : g∣M/A := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hu : g∣u := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have H := congrReduce55 hr hrel
  rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hS (Nat.dvd_mul_left S (B/A)))] at H
  have hd := Nat.dvd_of_mod_eq_zero H.symm
  have he := Nat.dvd_gcd hd hu
  rw [hDu.gcd_eq_one] at he
  exact Nat.dvd_one.mp he

#print axioms Stage61.inverseGoodSound61
#print axioms Stage61.slopeCoprimeU61
end Stage61
