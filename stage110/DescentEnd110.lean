import SmallEnd110

/-! Any solution above d descends by subtracting an integral multiple
of d from the second coordinate. -/
namespace Stage110
set_option maxHeartbeats 1900000

theorem descendEnd110 {d w r Z : ℕ} (hd : 0<d) (hw : 0<w) (hzd : d<Z)
    (he : r^2+d^2=((d*w)^2+1)*Z^2) :
    ∃ r' Z' : ℕ, 0<Z' ∧ Z'<Z ∧ d∣Z-Z' ∧ (w∣r' → w∣r) ∧ r'^2+d^2=((d*w)^2+1)*Z'^2 := by
  have hz : 0<Z := by omega
  have hr : d*w*Z<r := by
    by_contra! h
    linarith only [he,Nat.pow_le_pow_left h 2,Nat.pow_lt_pow_left hzd (by decide : 2≠0)]
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hr.le
  have hl0 : 0<l := by omega
  rw [hl] at he
  have hid : Z^2=2*d*w*l*Z+l^2+d^2 := by linarith only [he]
  have hlt : 2*d*w*l<Z := by
    by_contra! h
    linarith only [hid,Nat.mul_le_mul_right Z h,show 0<l^2 by positivity,show 0 ≤ d^2 by positivity]
  obtain ⟨V,hV⟩ := Nat.exists_eq_add_of_le hlt.le
  have hv : V<Z := by
    have : 0<2*d*w*l := by positivity
    omega
  have heq : Z*V=l^2+d^2 := by linarith only [hid,congrArg (· * Z) hV]
  obtain ⟨r',hor,hr'⟩ : ∃ r' : ℕ, (r'+d*w*V=l ∨ r'+l=d*w*V) ∧ r'^2+2*d*w*V*l=(d*w*V)^2+l^2 := by
    rcases le_total (d*w*V) l with h|h
    · obtain ⟨z,hz'⟩ := Nat.exists_eq_add_of_le h
      exact ⟨z,Or.inl (by omega),by rw [hz'];ring⟩
    obtain ⟨z,hz'⟩ := Nat.exists_eq_add_of_le h
    exact ⟨z,Or.inr (by omega),by rw [hz'];linarith only [congrArg (· * l) hz']⟩
  refine ⟨r',V,by omega,hv,⟨2*w*l,?_⟩,?_,?_⟩
  · rw [show Z-V=2*d*w*l by omega];ring
  · intro h
    have hlw : w∣l := by
      have hv' : w∣d*w*V := dvd_mul_of_dvd_left (dvd_mul_left w d) V
      rcases hor with h'|h'
      · rw [←h']
        exact dvd_add h hv'
      exact (Nat.dvd_add_right h).mp (h'.symm ▸ hv')
    rw [hl]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left w d) Z) hlw
  linarith only [heq,hr',congrArg (· * V) hV]

theorem normEnd110 {p h d w r Z : ℕ} (hp : p.Prime) (hp2 : p≠2) (hh : 0<h)
    (hd : d=p^h) (hw : 1<w) (hz : 0<Z) (hn : ¬p∣Z)
    (he : r^2+d^2=((d*w)^2+1)*Z^2) : False := by
  have hpd : p∣d := by rw [hd];exact dvd_pow_self p hh.ne'
  have hd0 : 0<d := by rw [hd];have := hp.pos;positivity
  induction Z using Nat.strong_induction_on generalizing r with
  | h Z ih =>
    rcases lt_trichotomy Z d with h|h|h
    · exact smallEnd110 hp hp2 hd hw hz h hn he
    · exact hn (h.symm ▸ hpd)
    obtain ⟨r',V,hv,hlt,hdv,_,he'⟩ := descendEnd110 hd0 (by omega : 0<w) h he
    apply ih V hlt hv _ he'
    intro hpv
    apply hn
    have := dvd_add (hpd.trans hdv) hpv
    rwa [Nat.sub_add_cancel hlt.le] at this

theorem pellDivEnd110 {w r Z : ℕ} (hw : 0<w) (hz : 0<Z)
    (he : r^2+1=(w^2+1)*Z^2) : w∣r := by
  induction Z using Nat.strong_induction_on generalizing r with
  | h Z ih =>
    by_cases h : 1<Z
    · obtain ⟨r',V,hv,hlt,_,hr,he'⟩ :=
        descendEnd110 (by decide : 0<1) hw h (r:=r) (by simpa using he)
      exact hr (ih V hlt hv (by simpa using he'))
    rw [show Z=1 by omega,one_pow,mul_one] at he
    rw [(Nat.pow_left_inj (by decide : 2≠0)).mp (Nat.add_right_cancel he)]
end Stage110
