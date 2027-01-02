import Power111

/-! A cubic equation for arbitrary matches. All three rows may lose
multiplicity. The parameters u,v need not be relatively prime. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

theorem peel111 {Z : ℕ} (hZ : 0<Z) :
    ∃ c r : ℕ, 0<c ∧ 0<r ∧ Z=c*r^3 ∧ ∀ p : ℕ, p.Prime → c.factorization p≤2 := by
  induction Z using Nat.strong_induction_on with
  | h Z ih =>
    by_cases h : ∃ p : ℕ, p.Prime ∧ p^3∣Z
    · obtain ⟨p,hp,r,hr⟩ := h
      have hr0 : 0<r := Nat.pos_of_mul_pos_left (a:=p^3) (by omega)
      have hrZ : r<Z := by
        rw [hr]
        exact (one_mul r).symm.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow
          (by decide : 3≠0) hp.one_lt) hr0)
      obtain ⟨c,s,hc,hs,he,hb⟩ := ih r hrZ hr0
      exact ⟨c,p*s,hc,Nat.mul_pos hp.pos hs,by rw [hr,he,mul_pow];ring,hb⟩
    refine ⟨Z,1,hZ,by decide,by simp,?_⟩
    intro p hp
    by_contra! hgt
    exact h ⟨p,hp,(hp.pow_dvd_iff_le_factorization hZ.ne').mpr hgt⟩

theorem cube111 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) :
    u≠v ∧ ∃ c r : ℕ, 0<c ∧ 0<r ∧ c∣v*(u-v+(v-u))^2 ∧
      u*(x+1)^2+v=c*r^3+u := by
  let Z := u*(x*(x+2))+v
  let D := u-v+(v-u)
  have hz : 0<Z := by unfold Z;positivity
  have heq : u*(x+1)^2+v=Z+u := by unfold Z;ring
  have hvy : v*(y+1)=(x+1)*Z := by
    have hh := congrArg (v * ·) (show y-x+x=y by omega)
    dsimp only at hh
    rw [mul_add,he] at hh
    unfold block95 at hh
    unfold Z
    linarith only [hh]
  have hne : u≠v := by
    intro h
    have hh : v*(y+1)=v*(x+1)^3 := by rw [hvy];unfold Z;rw [h];ring
    exact noBase98 hx hxy hs (i:=1) (by decide) (p:=x+1) (by omega)
      (a:=1) (by decide) (pow_one _).symm (Nat.eq_of_mul_eq_mul_left hv hh)
  have hd : 0<D := by unfold D;omega
  obtain ⟨c,r,hc,hr,hzcr,hcap⟩ := peel111 hz
  refine ⟨hne,c,r,hc,hr,?_,by rw [heq,hzcr]⟩
  change c∣v*D^2
  apply (Nat.factorization_prime_le_iff_dvd hc.ne' (by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul hv.ne' (by positivity),Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul]
  by_cases hpd : p∣D
  · have := hp.factorization_pos_of_dvd hd.ne' hpd
    have := hcap p hp
    omega
  by_cases hpc : p∣c
  · have hpz : p∣Z := by rw [hzcr];exact dvd_mul_of_dvd_left hpc _
    have hpy : ¬p∣y+1 := by
      intro h
      have hpx := (hs 1 (by decide) p hp).mpr h
      have hm := dvd_mul_of_dvd_right (dvd_pow hpx (by decide : 2≠0)) u
      apply hpd
      unfold D
      rcases le_total u v with hle|hle
      · rw [Nat.sub_eq_zero_of_le hle,zero_add]
        have := Nat.dvd_sub hpz hm
        rwa [show Z-u*(x+1)^2=v-u by omega] at this
      rw [Nat.sub_eq_zero_of_le hle,add_zero]
      have := Nat.dvd_sub hm hpz
      rwa [show u*(x+1)^2-Z=u-v by omega] at this
    have hcv : c∣v*(y+1) := by rw [hvy,hzcr];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hh := (Nat.factorization_le_iff_dvd hc.ne' (by positivity)).mpr hcv p
    rw [Nat.factorization_mul hv.ne' (by omega),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hpy] at hh
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hpc]
  exact Nat.zero_le _

end Stage111
