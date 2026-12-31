import Inverse51
import OrbitSound51
namespace Stage51

/-- A feasible cyclic index satisfying the linear log congruence is in
    the one class searched by the finite verifier. -/
theorem localCongruenceComplete (T : Item) (u j e i : Nat)
    (hG : 0<T.G) (hL : T.G*T.N=T.L) (hi : i<T.L)
    (hinv : (T.S*T.inv)%T.G=1%T.G)
    (hz : (T.S*i+((j%T.L)*T.l2)%T.L)%T.G=0)
    (hh : hit T u (((j%T.L)*T.l2)%T.L) (((e%T.L)*T.l3)%T.L) i=true) :
    localOK T u j e=true := by
  have he := inverseClass T.S T.inv (((j%T.L)*T.l2)%T.L) i T.G hG hinv hz
  exact localIndexComplete T u j e i hG hL hi he hh

end Stage51
#print axioms Stage51.localCongruenceComplete
