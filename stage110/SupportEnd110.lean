import GcdEnd110

/-! A square central pair needs a prime other than 3 in the quotient. -/
namespace Stage110
open Stage98 Stage107
set_option maxHeartbeats 1900000

theorem unitEnd110 {W N X : ℕ} (hw : 0<W) (hx : 0<X) (hh : W∣X)
    (he : N^2+W^2=(W^2+1)*X^2) (hs : ∀ p : ℕ, p.Prime → p∣N → p∣W) :
    W=X := by
  have hn : W∣N := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    apply (Nat.dvd_add_left (dvd_refl _)).mp
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hh _) _
  obtain ⟨r,hr⟩ := hn
  obtain ⟨Z,hZ⟩ := hh
  rw [hr,hZ] at he
  have he' : r^2+1=(W^2+1)*Z^2 := by
    apply Nat.mul_left_cancel (show 0<W^2 by positivity)
    linarith only [he]
  have hz : 0<Z := Nat.pos_of_mul_pos_left (a:=W) (by omega)
  by_cases h : Z=1
  · rw [hZ,h,mul_one]
  have hlt : W<r := by
    by_contra! hle
    have := Nat.mul_lt_mul_of_pos_left
      (show 1<Z^2 by nlinarith only [show 1<Z by omega]) (show 0<W^2+1 by positivity)
    linarith only [this,he',Nat.pow_le_pow_left hle 2]
  obtain ⟨p,hp,hpr,hpw⟩ := minusPell107 hw hlt (pellDivEnd110 hw hz he') he'
  exact False.elim (hpw (hs p hp (by rw [hr];exact dvd_mul_of_dvd_right hpr _)))

theorem supportEnd110 {W N X : ℕ} (hw : 0<W) (hx : 0<X)
    (he : N^2+W^2=(W^2+1)*X^2) (hs : ∀ p : ℕ, p.Prime → p∣N → p∣W)
    (hne : W≠X) (hg : 1<W.gcd X) :
    ∃ p : ℕ, p.Prime ∧ p≠3 ∧ p∣W ∧ X.factorization p<W.factorization p := by
  let G := W.gcd X
  have hG : G∣W := Nat.gcd_dvd_left _ _
  have hq : 1<W/G := by
    have hh : 0<W/G := Nat.div_pos (Nat.gcd_le_left X hw) (show 0<G by omega)
    by_contra! h
    have hh' : W/G=1 := by omega
    have hge := Nat.mul_div_cancel' hG
    rw [hh',mul_one] at hge
    exact hne (unitEnd110 hw hx (show W∣X by rw [←hge];exact Nat.gcd_dvd_right _ _) he hs)
  by_contra! h
  obtain ⟨k,hk,hpow⟩ := pureSupport98 hq (p:=3) (by
    intro p hp hpd
    by_contra hp3
    have hpw : p∣W := hpd.trans (Nat.div_dvd_of_dvd hG)
    have hle := h p hp hp3 hpw
    have hv := hp.factorization_pos_of_dvd (show W/G≠0 by omega) hpd
    unfold G at hv
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd hw.ne' hx.ne',
      Finsupp.tsub_apply,Finsupp.inf_apply] at hv
    omega)
  exact gcdEnd110 Nat.prime_three (by decide) hk hx hg he hpow

end Stage110
