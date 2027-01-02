import PolyReverse114
import GcdReverse114

/-! Exact signatures at every divisor of the numerator in another row. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2000000

theorem unitReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i : ℕ} (hi : i≤2) : u.Coprime (num112 x y i) := by
  obtain ⟨_,_,hd,_,_,_,_,_,hm⟩ := row112 hx hxy hs hu hv hc he hi
  apply Nat.coprime_of_dvd
  intro p hp hpu hpn
  have h := Nat.dvd_gcd ((hm.dvd_iff hpu).mp hpn) hpn
  exact hp.not_dvd_one (by simpa only [hd.gcd_eq_one] using h)

theorem rowsReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j m : ℕ} (hi : i≤2) (hj : j≤2) (hne : i≠j) (hm : m∣num112 x y i) :
    let n := num112 x y j
    let d := den112 x y j
    let F := formReverse114 i j n d
    u*F+(if i=1 then v else 0)*n^2 ≡ (if i=1 then u else 2*u+v)*n^2 [MOD m] ∧
    F.gcd m=(if i=1 then u-v+(v-u) else 2*u+v).gcd m := by
  intro n d F
  obtain ⟨_,_,_,_,hyi,_,_,hzi,_⟩ := row112 hx hxy hs hu hv hc he hi
  obtain ⟨_,hdn,_,_,_,_,hej,_⟩ := row112 hx hxy hs hu hv hc he hj
  have hz : m∣poly112 x u v i := by rw [←hzi];exact dvd_mul_of_dvd_right hm _
  have h := polyReverse114 hi hj hne hdn.le (hm.trans hyi) hz hej
  refine ⟨h,?_⟩
  have h1 := (unitReverse114 hx hxy hs hu hv hc he hi).of_dvd_right hm
  have h2 := (separate112 hx hxy hs hi hj hne).1.symm.of_dvd_right hm
  have hh := gcdReverse114 h1 (h2.pow_left 2) h
  by_cases hi1 : i=1 <;> simpa only [F,n,d,hi1,↓reduceIte,Nat.sub_zero,Nat.zero_sub,add_zero] using hh

theorem outerReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j m : ℕ} (hi : i+j=2) (hne : i≠j) (hm : m∣num112 x y i) :
    let n := num112 x y j
    let d := den112 x y j
    u*(2*(n-d)*(n+2*d)) ≡ (2*u+v)*n^2 [MOD m] ∧
    (2*(n-d)*(n+2*d)).gcd m=(2*u+v).gcd m := by
  have hi1 : i≠1 := by omega
  have hj1 : j≠1 := by omega
  simpa only [formReverse114,hi1,hj1,↓reduceIte,zero_mul,add_zero] using
    rowsReverse114 hx hxy hs hu hv hc he (by omega : i≤2) (by omega : j≤2) hne hm

theorem innerReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {j m : ℕ} (hj : j=0 ∨ j=2) (hm : m∣num112 x y 1) :
    let n := num112 x y j
    let d := den112 x y j
    u*(n-d)^2+v*n^2 ≡ u*n^2 [MOD m] ∧
    ((n-d)^2).gcd m=(u-v+(v-u)).gcd m := by
  simpa only [formReverse114,↓reduceIte] using rowsReverse114 hx hxy hs hu hv hc he
    (by decide : 1≤2) (by omega : j≤2) (by omega) hm

end Stage114
