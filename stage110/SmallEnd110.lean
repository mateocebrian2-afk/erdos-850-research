import Fixed109

/-! A base case for the norm descent at an odd prime power. -/
namespace Stage110
set_option maxHeartbeats 1800000

private theorem nextSquareEnd110 {k l : ℕ} (h : k^2<l^2) :
    k^2+2*k+1≤l^2 := by
  have hh : k<l := by
    by_contra! h'
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left h' 2)) h
  linarith only [Nat.pow_le_pow_left (show k+1≤l from hh) 2]

theorem smallEnd110 {p h d w r Z : ℕ} (hp : p.Prime) (hp2 : p≠2) (hd : d=p^h)
    (hw : 1<w) (hz : 0<Z) (hzd : Z<d) (hn : ¬p∣Z)
    (he : r^2+d^2=((d*w)^2+1)*Z^2) : False := by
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
  have hor : d^2∣L ∨ d^2∣r+Z := by
    by_cases h : p∣r+Z
    · have h' : ¬p∣L := by
        intro h''
        apply hn
        have h2 : p∣2*Z := (Nat.dvd_add_right h'').mp (by rwa [show L+2*Z=r+Z by omega])
        exact (hp.dvd_mul.mp h2).resolve_left (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
      right
      exact (show Nat.Coprime (d^2) L by
        rw [hd];exact ((hp.coprime_iff_not_dvd.mpr h').pow_left _).pow_left _).dvd_of_dvd_mul_right hv
    left
    exact (show Nat.Coprime (d^2) (r+Z) by
      rw [hd];exact ((hp.coprime_iff_not_dvd.mpr h).pow_left _).pow_left _).dvd_of_dvd_mul_left hv
  rcases hor with ⟨m,hm⟩|⟨m,hm⟩
  · have hm0 : 0<m := Nat.pos_of_mul_pos_left (a:=d^2) (by omega)
    rw [←hl,hm] at he
    have hh : (w*Z)^2=(m*d)^2+2*m*Z+1 := by
      apply Nat.mul_left_cancel (show 0<d^2 by positivity)
      linarith only [he]
    have hlt := Nat.mul_lt_mul_of_pos_left hzd hm0
    have := nextSquareEnd110 (show (m*d)^2<(w*Z)^2 by omega)
    linarith only [this,hh,hlt]
  have hm0 : 0<m := Nat.pos_of_mul_pos_left (a:=d^2) (by omega)
  have hh : (w*Z)^2+2*m*Z=(m*d)^2+1 := by
    apply Nat.mul_left_cancel (show 0<d^2 by positivity)
    linarith only [he,congrArg (· ^2) hm,congrArg (Z* ·) hm]
  have hl' : 1≤m*Z := Nat.mul_pos hm0 hz
  have hlt : w*Z<m*d := by
    by_contra! h
    linarith only [Nat.pow_le_pow_left h 2,hh,hl']
  have hsq : (w*Z)^2+2*(m*d)≤(m*d)^2+1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show w*Z+1≤m*d from hlt)
    rw [hk]
    linarith only [show 0 ≤ k^2 by positivity,show 0 ≤ w*Z*k by positivity]
  linarith only [hh,hsq,Nat.mul_lt_mul_of_pos_left hzd hm0]

end Stage110
