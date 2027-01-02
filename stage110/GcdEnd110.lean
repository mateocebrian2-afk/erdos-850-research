import DescentEnd110

/-! If N²+W²=(W²+1)X² with gcd(W,X)>1, the quotient of W
by this gcd cannot be an odd prime power. No support hypothesis is used. -/
namespace Stage110
set_option maxHeartbeats 1500000

theorem reducedEnd110 {p h d w N X : ℕ} (hp : p.Prime) (hp2 : p≠2) (hh : 0<h)
    (hd : d=p^h) (hw : 1<w) (hx : 0<X) (hwx : w∣X) (hn : ¬p∣X/w)
    (he : N^2+(d*w)^2=((d*w)^2+1)*X^2) : False := by
  have hw0 : 0<w := by omega
  have hN : w∣N := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    apply (Nat.dvd_add_left (pow_dvd_pow_of_dvd (dvd_mul_left w d) 2)).mp
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hwx _) _
  obtain ⟨r,hr⟩ := hN
  obtain ⟨Z,hZ⟩ := hwx
  rw [hZ,Nat.mul_div_cancel_left _ hw0] at hn
  rw [hr,hZ] at he
  apply normEnd110 (r:=r) hp hp2 hh hd hw (Nat.pos_of_mul_pos_left (a:=w) (by omega)) hn
  apply Nat.mul_left_cancel (show 0<w^2 by positivity)
  linarith only [he]

theorem gcdEnd110 {p h W N X : ℕ} (hp : p.Prime) (hp2 : p≠2) (hh : 0<h)
    (hx : 0<X) (hg : 1<W.gcd X) (he : N^2+W^2=(W^2+1)*X^2) :
    W / W.gcd X ≠ p^h := by
  intro hd
  have hpd : p∣W / W.gcd X := by rw [hd];exact dvd_pow_self p hh.ne'
  have hn : ¬p∣X / W.gcd X := by
    intro h
    have := Nat.dvd_gcd hpd h
    rw [(Nat.coprime_div_gcd_div_gcd (show 0<W.gcd X by omega)).gcd_eq_one] at this
    exact hp.not_dvd_one this
  apply reducedEnd110 (N:=N) hp hp2 hh hd hg hx (Nat.gcd_dvd_right _ _) hn
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

end Stage110
