import Good59
import Dyadic54
namespace Stage59
open Stage51 Stage55 Stage54
set_option maxHeartbeats 0

/-- All the arithmetic filters in the new cubic branches follow from the
    explicit source-equation consequences. No candidate exclusion is assumed. -/
theorem rootLevelGood59 (s : Case) (p q a b C d t M n : Nat)
    (hu : s.u=3 ∨ s.u=9) (htu : s.u≤t)
    (hp : p%2=1) (hb : 2∣b) (hc : a+3≤C)
    (ha : 5≤a) (hao : a%2=1)
    (hab : a.Coprime b) (hcd : C.Coprime d) (htuco : t.Coprime s.u)
    (hdy : 2^(a-2)∣t-s.u)
    (hx : 2^a*p^b+1=3*q) (hy : 2^C*p^d+1=3^t*q^s.u)
    (hAS : s.A.Coprime s.S) (hAb : s.A∣b)
    (hrel : b*s.S%M=d*s.A%M) (hM : 0<M) (hn : n∣M)
    (hpart : n.gcd 4096∣64) :
    good s n (detRep55 s.A s.S a C M%n) ((t-s.u)%n) (req54 s.A)=true := by
  apply goodFromArithmetic59 s b d a C (t-s.u) (detRep55 s.A s.S a C M%n) n (req54 s.A)
    hAS hab hcd (congrReduce55 hn hrel) (detRepCong55 s.A s.S a C M n hM hn)
    (gcdESub55 t s.u htu htuco) _ hpart ha hao hu hdy
    (binaryRule55 p a b C d (t-s.u) s.u hp hb hc (equationLink55 p q a b C d t s.u htu hx hy))
  exact reqDiv54 s.A b a (t-s.u) ha hao hab.gcd_eq_one hAb hdy

#print axioms Stage59.rootLevelGood59
end Stage59
