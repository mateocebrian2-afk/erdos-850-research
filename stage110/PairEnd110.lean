import TwoEnd110
/-! In a match with two square central factors the excess quotient needs
at least two distinct primes, even without any rank condition. -/
namespace Stage110
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2300000

theorem reducedTwoEnd110 {h d w N X : ℕ} (hd : d=2*(2^h)) (hw : 1<w)
    (hx : 0<X) (hwx : w∣X) (hn : ¬2∣X/w)
    (he : N^2+(d*w)^2=((d*w)^2+1)*X^2) : d=2*w := by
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
  apply normTwoEnd110 (r:=r) hd hw (Nat.pos_of_mul_pos_left (a:=w) (by omega)) hn
  apply Nat.mul_left_cancel (show 0<w^2 by positivity)
  linarith only [he]

theorem twoPrimesEnd110 {W N X : ℕ}
    (hx : 0<X) (hg : 1<W.gcd X) (he : N^2+W^2=(W^2+1)*X^2)
    (hl : 1<W / W.gcd X) (ho : ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣W) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p*q∣W / W.gcd X := by
  let G := W.gcd X
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hl.ne'
  by_contra! h
  obtain ⟨k,hk,hpow⟩ := pureSupport98 hl (p:=p) (by
    intro q hq hqd
    by_contra hne
    exact h q p hq hp hne ((hq.coprime_iff_not_dvd.mpr
      (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp hne)).mul_dvd_of_dvd_of_dvd hqd hpd))
  obtain rfl : p=2 := by
    by_contra hne
    exact gcdEnd110 hp hne hk hx hg he hpow
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,pow_one] at hpow
  have hn : ¬2∣X / G := by
    intro h
    have := Nat.dvd_gcd hpd h
    rw [(Nat.coprime_div_gcd_div_gcd (show 0<W.gcd X by omega)).gcd_eq_one] at this
    exact Nat.prime_two.not_dvd_one this
  have heq := reducedTwoEnd110 (N:=N) hpow hg hx (Nat.gcd_dvd_right _ _) hn
    (by rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)])
  have hg' : G=2^l := by omega
  obtain ⟨q,hq,hq2,hqw⟩ := ho
  have hh : W=(2*(2^l))*2^l := by
    have h' := Nat.div_mul_cancel (Nat.gcd_dvd_left W X)
    rw [hpow,show W.gcd X=2^l from hg'] at h'
    exact h'.symm
  rw [hh] at hqw
  have hq' : q∣2 := by
    rcases hq.dvd_mul.mp hqw with h'|h'
    · exact (hq.dvd_mul.mp h').elim id hq.dvd_of_dvd_pow
    exact hq.dvd_of_dvd_pow h'
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq')

theorem pairEnd110 {x y t J K W N : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (he : 2∣t) (hK : K=W^2) (hB : (y+1)/(x+1)=N^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p*q∣W / W.gcd (x+1) := by
  obtain ⟨B,hb,hy,hc,hsB⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  rw [hy,Nat.mul_div_cancel_left _ (by omega : 0<x+1)] at hB
  have ht' : t=2*(K+1) := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  rw [ht'] at hc
  have eq : B+K=(K+1)*(x+1)^2 := by linarith only [hc]
  have hw : 0<W := by
    obtain ⟨hj,_,_⟩ := privatePrime107 hx hxy hs hd ht hred
    have hk : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
    by_contra! h
    rw [show W=0 by omega] at hK
    norm_num at hK
    omega
  have hsup (p : ℕ) (hp : p.Prime) (hpN : p∣N) : p∣W := by
    have hpb : p∣B := by rw [hB];exact dvd_pow hpN (by decide)
    suffices p∣W^2 from hp.dvd_of_dvd_pow this
    rw [←hK]
    apply (Nat.dvd_add_right hpb).mp
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_pow (hsB p hp hpb) (by decide)) _
  have hg : 1<W.gcd (x+1) := by
    obtain ⟨q,hq,hqb⟩ := Nat.exists_prime_and_dvd hb.ne'
    have hqX := hsB q hq hqb
    rw [hB] at hqb
    have hqw := hsup q hq (hq.dvd_of_dvd_pow hqb)
    exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw) (Nat.dvd_gcd hqw hqX))
  have hne : W≠x+1 := by
    intro heq
    have hb4 : B=(x+1)^4 := by rw [hK,heq] at eq;linarith only [eq]
    apply rankTwo98 hx hxy hs (by decide : 1≤2) (by decide : 0<5) (by decide : 0<1)
    rw [hy,hb4,pow_one]
    ring
  rw [hK,hB] at eq
  apply twoPrimesEnd110 (by omega : 0<x+1) hg eq
  · have hh := Nat.div_pos (Nat.gcd_le_left (x+1) hw) (show 0<W.gcd (x+1) by omega)
    by_contra! h
    have hge := Nat.mul_div_cancel' (Nat.gcd_dvd_left W (x+1))
    rw [show W / W.gcd (x+1)=1 by omega,mul_one] at hge
    exact hne (unitEnd110 hw (by omega) (show W∣x+1 by rw [←hge];exact Nat.gcd_dvd_right _ _) eq hsup)
  obtain ⟨p,q,hp,hq,hne',_,hpq⟩ := multipleCenter107 hx hxy hs ((denominator106 hx hxy).mp hd)
    ht ht' (by rw [hK];positivity)
  rw [hK] at hpq
  by_cases hp2 : p=2
  · exact ⟨q,hq,by omega,hq.dvd_of_dvd_pow ((dvd_mul_left _ _).trans hpq)⟩
  exact ⟨p,hp,hp2,hp.dvd_of_dvd_pow ((dvd_mul_right _ _).trans hpq)⟩
end Stage110
