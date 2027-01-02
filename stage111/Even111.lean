import Center111

/-! A rank-free obstruction on the *reduced* normalized difference. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

theorem even111 {x y u v p : ℕ} (hx : 0<x) (hu : 0<u) (hv : 0<v)
    (hxy : x<y) (hne : u≠v) (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    (hr : rise106 x y 1 p 3) :
    (u-v+(v-u)).factorization p=2*(x+1).factorization p := by
  let Z := u*(x*(x+2))+v
  let D := u-v+(v-u)
  have hz : 0<Z := by unfold Z;positivity
  have hd : 0<D := by unfold D;omega
  have heq : u*(x+1)^2+v=Z+u := by unfold Z;ring
  have hvy : v*(y+1)=(x+1)*Z := by
    have hh := congrArg (v * ·) (show y-x+x=y by omega)
    dsimp only at hh
    rw [mul_add,he] at hh
    unfold block95 at hh
    unfold Z
    linarith only [hh]
  obtain ⟨hp,hpx,hrise⟩ := hr
  have hh := congrArg (fun z : ℕ => z.factorization p) hvy
  dsimp only at hh
  rw [Nat.factorization_mul hv.ne' (by omega),Finsupp.add_apply,Nat.factorization_mul
    (by omega) hz.ne',Finsupp.add_apply] at hh
  have hhigh : 2*(x+1).factorization p<Z.factorization p := by omega
  have hpz : p∣Z := (hp.dvd_iff_one_le_factorization hz.ne').mpr (by omega)
  have hpu : ¬p∣u := by
    intro h
    have hpv : p∣v := (Nat.dvd_add_right (dvd_mul_of_dvd_left h (x*(x+2)))).mp hpz
    have := Nat.dvd_gcd h hpv
    rw [hc.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have hh' (k : ℕ) (hk : k≤Z.factorization p) :
      k≤D.factorization p ↔ k≤2*(x+1).factorization p := by
    have hpd := (hp.pow_dvd_iff_le_factorization hz.ne').mpr hk
    have hfact : (u*(x+1)^2).factorization p=2*(x+1).factorization p := by
      rw [Nat.factorization_mul hu.ne' (by positivity),Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpu,zero_add,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul]
    rw [←hfact,←hp.pow_dvd_iff_le_factorization hd.ne',←hp.pow_dvd_iff_le_factorization (by positivity)]
    unfold D
    rcases le_total u v with h|h
    · have hZ : Z=u*(x+1)^2+(u-v+(v-u)) := by omega
      rw [hZ] at hpd
      exact ⟨fun h => (Nat.dvd_add_left h).mp hpd,fun h => (Nat.dvd_add_right h).mp hpd⟩
    rw [show u*(x+1)^2=Z+(u-v+(v-u)) by omega,Nat.dvd_add_right hpd]
  have h1 := hh' (2*(x+1).factorization p) hhigh.le
  have h2 := hh' (2*(x+1).factorization p+1) hhigh
  change D.factorization p=_
  omega

theorem obstruction111 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) (hsize : v≤31*u ∨ ¬y+1∣(x+1)^3) :
    ∃ p : ℕ, rise106 x y 1 p 3 ∧ 0<(x+1).factorization p ∧
      (u-v+(v-u)).factorization p=2*(x+1).factorization p := by
  have hne := (cube111 hx hxy hs hu hv he).1
  by_cases hd : y+1∣(x+1)^3
  · obtain ⟨k,hk,hk31,_⟩ := smallCenter111 hx hxy hs hd
    have hsize := hsize.resolve_right (not_not.mpr hd)
    have h1 := Nat.mul_le_mul_left (y+1) hk31
    have h2 := Nat.mul_le_mul_right (y-x) hsize
    rw [he,mul_assoc] at h2
    have h3 := Nat.le_of_mul_le_mul_left (show u*block95 x≤u*(31*(y-x)) by
      linarith only [h2]) hu
    unfold block95 at h3
    exfalso
    linarith only [h1,h3,hk,show y-x+x=y by omega,hx]
  have hfail : ∃ p : ℕ, p.Prime ∧ ((x+1)^3).factorization p < (y+1).factorization p := by
    by_contra! h
    exact hd ((Nat.factorization_prime_le_iff_dvd (by omega) (by positivity)).mp h)
  obtain ⟨p,hp,h⟩ := hfail
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
  have hpy := (hp.dvd_iff_one_le_factorization (by omega : y+1≠0)).mpr (by omega)
  have hpx := (hs 1 (by decide) p hp).mpr hpy
  have hr : rise106 x y 1 p 3 := ⟨hp,hpx,h⟩
  exact ⟨p,hr,hp.factorization_pos_of_dvd (by omega) hpx,even111 hx hu hv hxy hne hc he hr⟩

end Stage111
