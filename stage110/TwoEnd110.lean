import MainEnd110

/-! The exceptional power of two in the norm descent forces d=2w. -/
namespace Stage110
set_option maxHeartbeats 2300000

private theorem splitTwoEnd110 {a b h : ℕ} (ha : ¬4∣a)
    (hd : (2*(2^h))^2∣a*b) : 2*(2^h)^2∣b := by
  let k := 2*(2^h)^2
  have hc (z : ℕ) (hz : ¬2∣z) : Nat.Coprime k z := by
    have := Nat.prime_two.coprime_iff_not_dvd.mpr hz
    exact this.mul_left ((this.pow_left _).pow_left _)
  rw [show (2*(2^h))^2=2*k by unfold k;ring] at hd
  by_cases hh : 2∣a
  · obtain ⟨z,rfl⟩ := hh
    rw [mul_assoc] at hd
    exact (hc z (by omega)).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hd)
  exact (hc _ hh).dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hd)

theorem smallTwoEnd110 {h d w r Z : ℕ} (hd : d=2*(2^h))
    (hw : 1<w) (hz : 0<Z) (hzd : Z<d) (hn : ¬2∣Z)
    (he : r^2+d^2=((d*w)^2+1)*Z^2) : d=2*w := by
  have hd0 : 0<d := by omega
  have hwz : 1<w*Z := hw.trans_le (Nat.le_mul_of_pos_right _ hz)
  have hr : Z<r := by
    by_contra! hr'
    have hlt := Nat.mul_lt_mul_of_pos_left
      (show 1<(w*Z)^2 by nlinarith only [hwz]) (show 0<d^2 by positivity)
    linarith only [he,hlt,Nat.pow_le_pow_left hr' 2]
  let L := r-Z
  have hl : L+Z=r := Nat.sub_add_cancel hr.le
  have hv : d^2∣(r+Z)*L := by
    apply (Nat.dvd_add_right (dvd_refl (d^2))).mp
    rw [show d^2+(r+Z)*L=d^2*(w*Z)^2 by
      linarith only [he,congrArg (fun z => (r+Z)*z) hl]]
    exact dvd_mul_right _ _
  let e := 2^h
  have he0 : 0<e := by unfold e;positivity
  have hd' : d=2*e := hd
  have hor : 2*e^2∣L ∨ 2*e^2∣r+Z := by
    rw [hd] at hv
    by_cases h : 4∣r+Z
    · right
      rw [mul_comm (r+Z) L] at hv
      exact splitTwoEnd110 (by omega : ¬4∣L) hv
    exact Or.inl (splitTwoEnd110 h hv)
  rcases hor with ⟨m,hm⟩|⟨m,hm⟩
  · have hm0 : 0<m := Nat.pos_of_mul_pos_left (a:=2*e^2) (by omega)
    rw [←hl,hm,hd'] at he
    have hh : (w*Z)^2=(m*e)^2+m*Z+1 := by
      apply Nat.mul_left_cancel (show 0<(2*e)^2 by positivity)
      linarith only [he]
    have hlt := Nat.mul_lt_mul_of_pos_left hzd hm0
    rw [hd'] at hlt
    have hgt : m*e<w*Z := by
      by_contra! hle
      linarith only [Nat.pow_le_pow_left hle 2,hh,show 0 ≤ m*Z by positivity]
    exfalso
    linarith only [Nat.pow_le_pow_left (show m*e+1≤w*Z from hgt) 2,hh,hlt]
  have hm0 : 0<m := Nat.pos_of_mul_pos_left (a:=2*e^2) (by omega)
  rw [hd'] at he hzd
  have hh : (w*Z)^2+m*Z=(m*e)^2+1 := by
    apply Nat.mul_left_cancel (show 0<(2*e)^2 by positivity)
    linarith only [he,congrArg (· ^2) hm,congrArg (Z* ·) hm]
  have hl' : 1≤m*Z := Nat.mul_pos hm0 hz
  have hlt : w*Z≤m*e := by
    by_contra! h
    linarith only [Nat.pow_lt_pow_left h (by decide : 2≠0),hh,hl']
  rcases hlt.eq_or_lt with h'|h'
  · rw [h'] at hh
    have hmz : m*Z=1 := by omega
    have hm1 : m=1 := by have := Nat.le_mul_of_pos_right m hz;omega
    have hz1 : Z=1 := by have := Nat.le_mul_of_pos_left Z hm0;omega
    rw [hm1,hz1,mul_one,one_mul] at h'
    omega
  have hsq : (w*Z)^2+2*(m*e)≤(m*e)^2+1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show w*Z+1≤m*e from h')
    rw [hk]
    linarith only [show 0 ≤ k^2 by positivity,show 0 ≤ w*Z*k by positivity]
  exfalso
  linarith only [hh,hsq,Nat.mul_lt_mul_of_pos_left hzd hm0]

theorem normTwoEnd110 {h d w r Z : ℕ} (hd : d=2*(2^h))
    (hw : 1<w) (hz : 0<Z) (hn : ¬2∣Z)
    (he : r^2+d^2=((d*w)^2+1)*Z^2) : d=2*w := by
  have hpd : 2∣d := by rw [hd];exact dvd_mul_right _ _
  have hd0 : 0<d := by rw [hd];positivity
  induction Z using Nat.strong_induction_on generalizing r with
  | h Z ih =>
    rcases lt_trichotomy Z d with h|h|h
    · exact smallTwoEnd110 hd hw hz h hn he
    · exact False.elim (hn (h.symm ▸ hpd))
    obtain ⟨r',V,hv,hlt,hdv,_,he'⟩ := descendEnd110 hd0 (by omega : 0<w) h he
    apply ih V hlt hv _ he'
    intro hpv
    apply hn
    have := dvd_add (hpd.trans hdv) hpv
    rwa [Nat.sub_add_cancel hlt.le] at this
end Stage110
