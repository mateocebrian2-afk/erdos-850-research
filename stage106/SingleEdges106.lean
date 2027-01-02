import GapIndependent98
import Gap95

/-! If the lower endpoints both divide the upper endpoints, each
endpoint separately must exceed the cubic cap. -/
namespace Stage106
open Stage95 Stage98
set_option maxHeartbeats 1300000

private theorem sizeSides106 {x y : ℕ} (hxy : x<y)
    (h0 : x∣y) (h2 : x+2∣y+2) (hg : 4≤(x+1).gcd (y+1)) :
    x*(4*x+10) ≤ 2*y ∧ (x+2)*(4*x+2) ≤ 2*(y+2) := by
  have hmass := Nat.le_of_dvd (show 0<2*(y-x) by omega) (massGap95 hxy)
  rw [mass95,Nat.gcd_eq_left h0,Nat.gcd_eq_left h2] at hmass
  have h := (Nat.mul_le_mul_right (x+2) (Nat.mul_le_mul_left x hg)).trans hmass
  rw [Nat.mul_sub] at h
  have := Nat.mul_le_mul_left 2 hxy.le
  have h' : x*4*(x+2)+2*x ≤ 2*y := by omega
  constructor <;> nlinarith only [h']

theorem leftGcdEdges106 {x y : ℕ} (hx : 6≤x) (hxy : x<y)
    (h0 : x∣y) (h2 : x+2∣y+2) (u0 : y∣x^3) :
    (x+1).gcd (y+1) < 4 := by
  by_contra! hg
  obtain ⟨v,hv⟩ := u0
  have hv0 : 0<v := Nat.pos_of_mul_pos_left (a:=y) (by rw [←hv]; positivity)
  have hh : x+2∣x^3+8 := by
    apply (Nat.dvd_add_left (dvd_mul_right (x+2) (2*x))).mp
    exact ⟨x^2+4,by ring⟩
  have hh' := dvd_mul_of_dvd_left h2 v
  have hv4 : 4≤v := by
    by_contra! h
    have hu := Nat.dvd_sub hh hh'
    rw [add_mul,←hv,Nat.add_sub_add_left] at hu
    have hm := Nat.le_of_dvd (show 0<8-2*v by omega) hu
    omega
  have hv4' : v≤4 := by
    by_contra! h
    have hu := Nat.dvd_sub hh' hh
    rw [add_mul,←hv,Nat.add_sub_add_left] at hu
    have hm := Nat.le_of_dvd (show 0<2*v-8 by omega) hu
    have hhx := (sizeSides106 hxy h0 h2 hg).1
    have hbound := Nat.mul_le_mul hhx (show x+10≤2*v by omega)
    nlinarith only [hbound,hv,hx,sq_nonneg x]
  rw [show v=4 by omega] at hv
  have hx3 : x+1∣x^3+1 := by
    apply (Nat.dvd_add_left (dvd_mul_right (x+1) x)).mp
    exact ⟨x^2+1,by ring⟩
  have h1 := (Nat.gcd_dvd_left (x+1) (y+1)).trans hx3
  have h2' := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (x+1) (y+1)) 4
  have hd := Nat.dvd_sub h2' h1
  rw [show (y+1)*4-(x^3+1)=3 by rw [add_mul,←hv]; omega] at hd
  have := Nat.le_of_dvd (by decide : 0<3) hd
  omega

theorem rightCubeEdges106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (h0 : x∣y) (h2 : x+2∣y+2) (u2 : y+2∣(x+2)^3)
    (hg : 4≤(x+1).gcd (y+1)) : y+2=(x+2)^3 := by
  obtain ⟨z,hz⟩ := u2
  have hz4 : z≤4 := by
    by_contra! h
    have hz' : x∣2*z-8 := by
      have hh : x∣(x+2)^3-8 := by
        refine ⟨x^2+6*x+12,?_⟩
        apply Nat.sub_eq_of_eq_add
        ring
      rw [hz,add_mul,Nat.add_sub_assoc (by omega)] at hh
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h0 z)).mp hh
    have hz8 : x+8≤2*z := by
      have := Nat.le_of_dvd (show 0<2*z-8 by omega) hz'
      omega
    have hh := (sizeSides106 hxy h0 h2 hg).2
    have hbound := Nat.mul_le_mul hh hz8
    nlinarith only [hbound,hz,hx,sq_nonneg x]
  have hz0 : 0<z := Nat.pos_of_mul_pos_left (a:=y+2) (by rw [←hz]; positivity)
  have hz1 : z≤1 := by
    by_contra! h
    have hx3 : x+1∣(x+2)^3-1 := by
      refine ⟨x^2+5*x+7,?_⟩
      apply Nat.sub_eq_of_eq_add
      ring
    have h1 := (Nat.gcd_dvd_left (x+1) (y+1)).trans hx3
    have h2' := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (x+1) (y+1)) z
    have hd := Nat.dvd_sub h1 h2'
    rw [show (x+2)^3-1-(y+1)*z=z-1 by rw [hz,show (y+2)*z=(y+1)*z+z by ring]; omega] at hd
    have := Nat.le_of_dvd (by omega : 0<z-1) hd
    omega
  rw [show z=1 by omega,mul_one] at hz
  exact hz.symm

private theorem sixSides106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) {i : ℕ} (hi : i≤2) :
    6≤(x+i).gcd (y+i) := by
  obtain ⟨p,q,hp,hq,hne,hpx,hqx⟩ := twoPrimes98 hx hxy hs hi
  have h := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_gcd hpx ((hs i hi p hp).mp hpx)) (Nat.dvd_gcd hqx ((hs i hi q hq).mp hqx))
  have hh := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0<x+i)) h
  rcases lt_or_gt_of_ne hne <;> nlinarith [hp.two_le,hq.two_le]

theorem leftEdges106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h0 : x∣y) (h2 : x+2∣y+2) (u0 : y∣x^3) : False := by
  have hx6 : 6≤x := (sixSides106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  have := leftGcdEdges106 hx6 hxy h0 h2 u0
  have := sixSides106 hx hxy hs (by decide : 1≤2)
  omega

theorem rightEdges106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h0 : x∣y) (h2 : x+2∣y+2) (u2 : y+2∣(x+2)^3) : False := by
  have := sixSides106 hx hxy hs (by decide : 1≤2)
  have hz := rightCubeEdges106 hx hxy h0 h2 u2 (by omega)
  exact noBase98 hx hxy hs (by decide : 2≤2) (by omega : 1<x+2) (by decide : 0<1)
    (pow_one _).symm hz

end Stage106
