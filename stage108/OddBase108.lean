import Block108

/-! No common base for the central pair when the step is odd and 3 divides K. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 1500000

theorem oddBase108 {q a b X : ℕ} (hq : 1<q) (hab : a<b)
    (ho : ¬2∣q^a) (h3 : 3∣q^a) (he : 2*q^b+q^a=(q^a+2)*X^2) : False := by
  let K := q^a
  let D := q^(b-a)
  have he' : K*(2*D+1)=(K+2)*X^2 := by
    unfold K D
    rw [mul_add,mul_one,mul_left_comm,←pow_add,Nat.add_sub_of_le hab.le]
    exact he
  have hc : K.Coprime (K+2) := Nat.coprime_self_add_right.mpr
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by unfold K;omega)))
  have hd : K+2∣2*D+1 := hc.symm.dvd_of_dvd_mul_left (by rw [he'];exact dvd_mul_right _ _)
  obtain ⟨L,hL⟩ := hd
  have hl : 0<L := Nat.pos_of_mul_pos_left (a:=K+2) (by omega)
  have hh : K*L=X^2 := by
    rw [hL,mul_left_comm] at he'
    exact Nat.eq_of_mul_eq_mul_left (by omega) he'
  have hcop : K.Coprime L := by
    apply Nat.coprime_of_dvd
    intro p hp hpk hpl
    have hpd : p∣D := dvd_pow (hp.dvd_of_dvd_pow hpk) (by omega)
    have hpd' : p∣2*D+1 := by rw [hL];exact dvd_mul_of_dvd_right hpl _
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpd 2)).mp hpd')
  obtain ⟨_,z,_,hz,_⟩ := splitSquares96 (show 0<K by unfold K;positivity) hl
    (show IsSquare (K*L) from ⟨X, by rw [hh,pow_two]⟩)
  rw [hcop.gcd_eq_one,one_mul] at hz
  have hd3 : 3∣D := dvd_pow (Nat.prime_three.dvd_of_dvd_pow h3) (by omega)
  have h' : (1:ZMod 3)=2*(z:ZMod 3)^2 := by
    rw [hz] at hL
    have h := congrArg (fun t : ℕ => (t:ZMod 3)) hL
    have hk3 : (K:ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr h3
    have hd3' : (D:ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd3
    simpa [hk3,hd3'] using h
  exact (by decide : ∀ z : ZMod 3, 1≠2*z^2) _ h'

theorem noOddPower108 {B K X m n : ℕ} (hk : 0<K) (hkb : K<B)
    (ho : ¬2∣K) (h3 : 3∣K) (hb' : 2*B+K=(K+2)*X^2)
    (hm : 0<m) (hn : 0<n) (he : K^m=B^n) : False := by
  have hg := Nat.gcd_pos_of_pos_left n hm
  have ha := Nat.div_pos (Nat.gcd_le_left n hm) hg
  have hb := Nat.div_pos (Nat.gcd_le_right m hn) hg
  have hh : K^(m/Nat.gcd m n)=B^(n/Nat.gcd m n) := by
    apply (Nat.pow_left_inj hg.ne').mp
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left m n),
      Nat.div_mul_cancel (Nat.gcd_dvd_right m n),he]
  obtain ⟨q,hq,eq,eb⟩ := commBase98 hk hkb ha hb (Nat.coprime_div_gcd_div_gcd hg) hh
  rw [eq,eb] at hkb hb'
  rw [eq] at ho h3
  exact oddBase108 hq ((Nat.pow_lt_pow_iff_right hq).mp hkb) ho h3 hb'

private theorem pairLe108 {B K i j r s : ℕ} (hb : 1<B) (hk : 1<K)
    (hn : ∀ m n : ℕ, 0<m → 0<n → K^m≠B^n)
    (h : B^i*K^j=B^r*K^s) (hl : j<s) : False := by
  have h1 : B^i=B^r*K^(s-j) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<K^j by positivity)
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel hl.le,h]
  have hi : r < i := by
    have hh := Nat.mul_lt_mul_of_pos_left
      (Nat.one_lt_pow (show s-j≠0 by omega) hk) (show 0<B^r by positivity)
    rw [←h1,mul_one] at hh
    by_contra! hle
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by omega) hle)) hh
  apply hn (s-j) (i-r) (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_left (show 0<B^r by positivity)
  rw [←h1,←pow_add,Nat.add_sub_of_le hi.le]

theorem oddRank108 {B K X i j r s : ℕ} (hk : 1<K) (hkb : K<B)
    (ho : ¬2∣K) (h3 : 3∣K) (hB : 2*B+K=(K+2)*X^2)
    (h : B^i*K^j=B^r*K^s) : i=r ∧ j=s := by
  have hn := fun m n hm hn =>
    noOddPower108 (m:=m) (n:=n) (by omega) hkb ho h3 hB hm hn
  have hb := hk.trans hkb
  rcases lt_trichotomy j s with hl|rfl|hl
  · exact False.elim (pairLe108 hb hk hn h hl)
  · exact ⟨(Nat.pow_right_inj hb).mp
      (Nat.eq_of_mul_eq_mul_right (show 0<K^j by positivity) h),rfl⟩
  exact False.elim (pairLe108 hb hk hn h.symm hl)

end Stage108

