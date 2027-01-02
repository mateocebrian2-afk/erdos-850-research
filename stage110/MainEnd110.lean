import SupportEnd110

/-! A rank-independent valuation obstruction, and a rank-six certificate
when the even step carries two squares and a high prime outside 3. -/
namespace Stage110
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2300000

theorem obstructionEnd110 {x y t J K W N : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (he : 2∣t) (hK : K=W^2) (hB : (y+1)/(x+1)=N^2) :
    ∃ p : ℕ, p.Prime ∧ p≠3 ∧ p∣K ∧ 2*(x+1).factorization p<K.factorization p := by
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
  obtain ⟨p,hp,hp3,hpw,hv⟩ := supportEnd110 hw (by omega : 0<x+1) eq hsup hne hg
  rw [hK]
  refine ⟨p,hp,hp3,dvd_pow hpw (by decide),?_⟩
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  omega

theorem rankEnd110 {x y t J K W N : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (he : 2∣t) (hK : K=W^2) (hB : (y+1)/(x+1)=N^2)
    {q : ℕ} (hq : rise106 x y 1 q 6) (hq3 : q≠3) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J := by
  by_contra hn
  obtain ⟨p,hp,hp3,hpk,hv⟩ := obstructionEnd110 hx hxy hs hd ht hred he hK hB
  exact (not_lt_of_ge (threshold107 hx hxy hs hd ht hred hn hq hq3 hp hpk hp3).1.le) hv

theorem outsideThreeEnd110 {x y t J K W N : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (he : 2∣t) (hK : K=W^2) (hB : (y+1)/(x+1)=N^2)
    (h3 : ¬3∣x+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J := by
  obtain ⟨_,q,_,_,_,_,_,hq,_⟩ := noLoss106 hx hxy hs hd
  exact rankEnd110 hx hxy hs hd ht hred he hK hB hq (by rintro rfl;exact h3 hq.2.1)

end Stage110
