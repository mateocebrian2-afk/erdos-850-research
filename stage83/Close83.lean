import Main83
import NativeOne83
import NativeFive83

namespace Stage83
open Cubic850

theorem checked83 : Check83 665280 := viaEmpty83 one83 five83

/-- No ordering of a,c or b,d, no extra lower bound on p, no height
    estimate and no externally supplied finite premise. -/
theorem noCubic83 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850) : False :=
  noCubicOfCheck83 h checked83

/-- Explicit form of the result, independent of the family notation. -/
theorem noPair83 {p q a c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hd : 5 ≤ d) (hr : 0 < r) (ht : 6 < t)
    (hx : 2^a*p^6+1 = 3^r*q) (hy : 2^c*p^d+1 = 3^t*q^3) : False :=
  noCubic83 (p:=p) (q:=q) (a:=a) (c:=c) (d:=d) (t:=t) (r:=r)
    ⟨hp,hq,h5,h11,ha,hc,by decide,by decide,hd,hr,by decide,by decide,ht,hx,hy⟩

end Stage83
#print axioms Stage83.checked83
#print axioms Stage83.noCubic83
#print axioms Stage83.noPair83
