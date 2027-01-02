import DataOuter112

/-! Two primes active at opposite endpoints and a third at the center.
The result holds for every match, including any number of losses. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2400000

theorem edgeOuter112 {x y u v i p : ℕ} (hx : 0<x) (hxy : x<y)
    (hv : 0<v) (he : v*(y-x)=u*block95 x) (hi : i=0 ∨ i=2)
    (hr : rise106 x y i p 1) (h3 : p=3 → (x+i).factorization p+1<(y+i).factorization p) :
    p∣2*u+v ∧ (p=3 → 9∣2*u+v) := by
  obtain ⟨m,hm,h⟩ := dataOuter112 hx hxy he hi
  let Z := 2*u+v+u*((x+i)*m)
  have hz : 0<Z := by unfold Z;positivity
  change v*(y+i)=(x+i)*Z at h
  have hh := congrArg (fun z : ℕ => z.factorization p) h
  dsimp only at hh
  rw [Nat.factorization_mul hv.ne' (by omega),Finsupp.add_apply,Nat.factorization_mul
    (by omega) hz.ne',Finsupp.add_apply] at hh
  obtain ⟨hp,hpx,hrise⟩ := hr
  constructor
  · have hpz : p∣Z := (hp.dvd_iff_one_le_factorization hz.ne').mpr (by omega)
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpx m) u)).mp hpz
  intro hp3
  have hhi := h3 hp3
  have hpz : p^2∣Z := (hp.pow_dvd_iff_le_factorization hz.ne').mpr (by omega)
  subst p
  have hpm : 3∣m := by omega
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (Nat.mul_dvd_mul hpx hpm) u)).mp hpz

theorem middleOuter112 {x y u v q : ℕ} (hx : 0<x) (hxy : x<y)
    (hv : 0<v) (he : v*(y-x)=u*block95 x) (hr : rise106 x y 1 q 1) :
    q∣u-v+(v-u) := by
  let Z := u*(x*(x+2))+v
  have hz : 0<Z := by unfold Z;positivity
  have heq : u*(x+1)^2+v=Z+u := by unfold Z;ring
  have hvy : v*(y+1)=(x+1)*Z := by
    have hh := congrArg (v * ·) (show y-x+x=y by omega)
    dsimp only at hh
    rw [mul_add,he] at hh
    unfold block95 at hh
    unfold Z
    linarith only [hh]
  obtain ⟨hp,hpx,hrise⟩ := hr
  have hh := congrArg (fun z : ℕ => z.factorization q) hvy
  dsimp only at hh
  rw [Nat.factorization_mul hv.ne' (by omega),Finsupp.add_apply,Nat.factorization_mul
    (by omega) hz.ne',Finsupp.add_apply] at hh
  have hpz : q∣Z := (hp.dvd_iff_one_le_factorization hz.ne').mpr (by omega)
  have hm := dvd_mul_of_dvd_right (dvd_pow hpx (by decide : 2≠0)) u
  rcases le_total u v with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    have := Nat.dvd_sub hpz hm
    rwa [show Z-u*(x+1)^2=v-u by omega] at this
  rw [Nat.sub_eq_zero_of_le h,add_zero]
  have := Nat.dvd_sub hm hpz
  rwa [show u*(x+1)^2-Z=u-v by omega] at this

theorem outer112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) :
    ∃ p r : ℕ, rise106 x y 0 p 1 ∧ rise106 x y 2 r 1 ∧ p≠r ∧
      p*r∣2*u+v ∧ (p=3 ∨ r=3 → 9∣2*u+v) ∧
      (∀ q : ℕ, q.Prime → q∣x+1 → p≠q ∧ r≠q) ∧
      ∃ q : ℕ, rise106 x y 1 q 1 ∧ q∣u-v+(v-u) := by
  obtain ⟨p,hp,h3p⟩ := boostOuter112 hx hxy hs (Or.inl rfl : 0=0 ∨ 0=2)
  obtain ⟨r,hr,h3r⟩ := boostOuter112 hx hxy hs (Or.inr rfl : 2=0 ∨ 2=2)
  obtain ⟨hpe,hpe3⟩ := edgeOuter112 hx hxy hv he (Or.inl rfl) hp h3p
  obtain ⟨hre,hre3⟩ := edgeOuter112 hx hxy hv he (Or.inr rfl) hr h3r
  have hpr := risesSeparate106 hx hxy (by decide) (by decide) (by decide)
    (by decide) (by decide) hp hr
  obtain ⟨q,hq⟩ := up106 hx hxy hs (i:=1) (k:=1) (by decide)
    (fun h => by rw [pow_one] at h;have := Nat.le_of_dvd (by omega) h;omega)
  refine ⟨p,r,hp,hr,hpr,((Nat.coprime_primes hp.1 hr.1).mpr hpr).mul_dvd_of_dvd_of_dvd hpe hre,
    fun h => h.elim hpe3 hre3,?_,q,hq,middleOuter112 hx hxy hv he hq⟩
  intro s hsp hsd
  constructor
  · rintro rfl
    exact (shared106 (by decide : 0≤2) (by decide : 1≤2) (by decide) hsp hp.2.1 hsd).2.elim
      (by omega) (by omega)
  rintro rfl
  exact (shared106 (by decide : 2≤2) (by decide : 1≤2) (by decide) hsp hr.2.1 hsd).2.elim
    (by omega) (by omega)

end Stage112
