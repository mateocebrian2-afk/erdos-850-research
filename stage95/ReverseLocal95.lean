import ReverseForm95

namespace Stage95
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

private theorem localDiv {x y U V : ℤ} (hx : U ∣ x) (hy : V ∣ y)
    (hu : U ∣ V^2) (hv : V ∣ U^5) (A B C D E G : ℤ) :
    U^3*V^2 ∣ x^13*A + x^8*y*B + x^3*y^2*C + x^2*y^4*D + x*y^6*E + y^8*G := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  obtain ⟨k,hk⟩ := hu
  obtain ⟨l,hl⟩ := hv
  refine ⟨l^2*s^13*A + l*s^8*t*B + s^3*t^2*C + k*s^2*t^4*D + k^2*s*t^6*E + k^3*t^8*G, ?_⟩
  calc
    _ = U^3*(U^5)^2*s^13*A + U^3*(U^5)*V*s^8*t*B + U^3*V^2*s^3*t^2*C +
        U^2*(V^2)*V^2*s^2*t^4*D + U*(V^2)^2*V^2*s*t^6*E + (V^2)^3*V^2*t^8*G := by ring
    _ = _ := by rw [hl,hk]; ring_nf; rw [hk]; ring

private theorem atCenter {x y U V : ℤ} (hx : U ∣ x) (hy : V ∣ y)
    (hu : U ∣ V^2) (hv : V ∣ U^5) :
    U^3*V^2 ∣ reverseForm95 x y := by
  have H := localDiv hx hy hu hv
    (5*x - 56*y)
    (273*x^4*y - 652*x^3*y^2 - 76*x^3 + 813*x^2*y^3 + 188*x^2*y - 512*x*y^4 + 46*x*y^2 + 466*x + 129*y^5 - 524*y^3 - 2608*y)
    (496*x^4*y^3 + 6368*x^4*y - 68*x^3*y^4 - 8467*x^3*y^2 - 474*x^3 - 82*x^2*y^5 + 5568*x^2*y^3 + 2522*x^2*y + 20*x*y^6 + 643*x*y^4 - 5678*x*y^2 + 10*x - 4648*y^5 + 6852*y^3 - 20*y)
    (3991*y^4 - 4638*y^2 + 10)
    (-1554*y^3 + 1666*y)
    (241*y^2 - 250)
  convert H using 1
  unfold reverseForm95 reverseCore95
  ring

private theorem atLeft {x y U V : ℤ} (hx : U ∣ x) (hy : V ∣ y)
    (hu : U ∣ V^2) (hv : V ∣ U^5) :
    U^3*V^2 ∣ reverseForm95 (x+1) (y+1) := by
  have H := localDiv hx hy hu hv
    (5*x - 56*y + 14)
    (273*x^4*y - 182*x^4 - 652*x^3*y^2 + 1320*x^3*y + 152*x^3 + 813*x^2*y^3 - 3920*x^2*y^2 + 1568*x^2*y + 1296*x^2 - 512*x*y^4 + 5570*x*y^3 - 8414*x*y^2 - 1842*x*y + 2644*x + 129*y^5 - 3834*y^4 + 14956*y^3 - 6422*y^2 - 8290*y + 2036)
    (1032*x^4*y^4 - 11744*x^4*y^3 + 19168*x^4*y^2 + 7616*x^4*y - 7168*x^4 + 3544*x^3*y^4 - 18272*x^3*y^3 + 3071*x^3*y^2 + 13100*x^3*y + 3228*x^3 - 82*x^2*y^5 + 6242*x^2*y^4 - 9354*x^2*y^3 - 18540*x^2*y^2 - 12088*x^2*y + 784*x^2 + 20*x*y^6 - 250*x*y^5 + 6343*x*y^4 + 25116*x*y^3 + 21652*x*y^2 - 1696*x*y + 160*x + 80*y^6 - 4828*y^5 - 27600*y^4 - 22848*y^3 + 1344*y^2 - 320*y)
    (4111*y^4 + 18124*y^3 + 13572*y^2 - 736*y + 160)
    (-1554*y^3 - 5924*y^2 - 4136*y + 304)
    (241*y^2 + 856*y + 620)
  convert H using 1
  unfold reverseForm95 reverseCore95
  ring

private theorem atRight {x y U V : ℤ} (hx : U ∣ x) (hy : V ∣ y)
    (hu : U ∣ V^2) (hv : V ∣ U^5) :
    U^3*V^2 ∣ reverseForm95 (x-1) (y-1) := by
  have H := atLeft (dvd_neg.mpr hx) (dvd_neg.mpr hy) hu hv
  convert H using 1
  unfold reverseForm95 reverseCore95
  ring

/-- At each prime the exponent is max(ν(a)−kν(b),0). -/
def revExcess95 (a b k : ℕ) := a / Nat.gcd a (b^k)

def revProduct95 (x y k : ℕ) :=
  revExcess95 x y k * revExcess95 (x+1) (y+1) k * revExcess95 (x+2) (y+2) k

private def cap (a b : ℕ) := Nat.gcd a (b^2)^3 * Nat.gcd b (a^5)^2

private theorem capData (a b : ℕ) : cap a b ∣ b^8 ∧
    (revExcess95 a b 2)^3 * (revExcess95 b a 5)^2 * cap a b = a^3*b^2 := by
  constructor
  · rw [show b^8=(b^2)^3*b^2 by ring]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) _) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) _)
  unfold cap revExcess95
  rw [mul_mul_mul_comm, ←mul_pow,←mul_pow,
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

private theorem capDvd (x y i : ℕ) (hi : i ≤ 2) :
    cap (x+i) (y+i) ∣ (reverseForm95 ((x:ℤ)+1) ((y:ℤ)+1)).natAbs := by
  let U := Nat.gcd (x+i) ((y+i)^2)
  let V := Nat.gcd (y+i) ((x+i)^5)
  have hu : U ∣ V^2 := by
    unfold V
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans
      (by rw [←pow_mul];exact dvd_pow_self _ (by decide : 5*2≠0)))
  have hv : V ∣ U^5 := by
    unfold U
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans
      (by rw [←pow_mul];exact dvd_pow_self _ (by decide : 2*5≠0)))
  have hx : (U:ℤ) ∣ (x:ℤ)+i := by exact_mod_cast (show U ∣ x+i from Nat.gcd_dvd_left _ _)
  have hy : (V:ℤ) ∣ (y:ℤ)+i := by exact_mod_cast (show V ∣ y+i from Nat.gcd_dvd_left _ _)
  have hu' : (U:ℤ) ∣ (V:ℤ)^2 := by exact_mod_cast hu
  have hv' : (V:ℤ) ∣ (U:ℤ)^5 := by exact_mod_cast hv
  have h : (U:ℤ)^3*(V:ℤ)^2 ∣ reverseForm95 ((x:ℤ)+1) ((y:ℤ)+1) := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · simpa only [Nat.cast_zero, add_zero] using atLeft hx hy hu' hv'
    · simpa only [Nat.cast_one] using atCenter hx hy hu' hv'
    have hh := atRight hx hy hu' hv'
    push_cast at hh
    rwa [show (x:ℤ)+2-1=x+1 by ring, show (y:ℤ)+2-1=y+1 by ring] at hh
  have hh := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast] at hh
  exact hh

private theorem combine (x y : ℕ) :
    cap x y * cap (x+1) (y+1) * cap (x+2) (y+2) ∣
      2^8*(reverseForm95 ((x:ℤ)+1) ((y:ℤ)+1)).natAbs := by
  have h0 := (capData x y).1
  have h1 := (capData (x+1) (y+1)).1
  have h2 := (capData (x+2) (y+2)).1
  have c01 := Nat.Coprime.of_dvd h0 h1
    ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right y)).pow 8 8)
  have hprod := c01.mul_dvd_of_dvd_of_dvd (capDvd x y 0 (by decide)) (capDvd x y 1 (by decide))
  have hg : Nat.gcd (cap x y * cap (x+1) (y+1)) (cap (x+2) (y+2)) ∣ 2^8 := by
    have hu := (Nat.gcd_dvd_left (cap x y * cap (x+1) (y+1)) (cap (x+2) (y+2))).trans
      (mul_dvd_mul h0 h1)
    rw [←mul_pow] at hu
    have hv := (Nat.gcd_dvd_right (cap x y * cap (x+1) (y+1)) (cap (x+2) (y+2))).trans h2
    have hc := Nat.dvd_gcd hu hv
    rw [Nat.pow_gcd_pow] at hc
    apply hc.trans
    apply pow_dvd_pow_of_dvd
    have H := Nat.gcd_dvd_right (y*(y+1)) (y+2)
    have H' := dvd_add (Nat.gcd_dvd_left (y*(y+1)) (y+2)) H
    rw [show y*(y+1)+(y+2)=y*(y+2)+2 by ring] at H'
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right H y)).mp H'
  rw [←Nat.gcd_mul_lcm]
  exact mul_dvd_mul hg (Nat.lcm_dvd hprod (capDvd x y 2 (by decide)))

/-- The factor 2^8 suffices even for opposite even valuations at the endpoints. -/
theorem reverseDiv95 (x y : ℕ) :
    (x*(x+1)*(x+2))^3*(y*(y+1)*(y+2))^2 ∣
      revProduct95 x y 2 ^ 3 * revProduct95 y x 5 ^ 2 *
      (2^8*(reverseForm95 ((x:ℤ)+1) ((y:ℤ)+1)).natAbs) := by
  have h := mul_dvd_mul (dvd_refl (revProduct95 x y 2 ^ 3 * revProduct95 y x 5 ^ 2)) (combine x y)
  convert h using 1
  unfold revProduct95
  symm
  calc
    _ = (revExcess95 x y 2^3 * revExcess95 y x 5^2 * cap x y) *
      (revExcess95 (x+1) (y+1) 2^3 * revExcess95 (y+1) (x+1) 5^2 * cap (x+1) (y+1)) *
      (revExcess95 (x+2) (y+2) 2^3 * revExcess95 (y+2) (x+2) 5^2 * cap (x+2) (y+2)) := by ring
    _ = _ := by rw [(capData _ _).2,(capData _ _).2,(capData _ _).2];ring

end Stage95
