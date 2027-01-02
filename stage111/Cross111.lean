import Balance111
import SplitGap111

/-! The step K cannot be absorbed by the square of the lower center. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

theorem cut111 {X Z : ℕ} (h : Z∣2*X^2) : Z∣2*(X.gcd Z)^2 := by
  have hh : Z∣2*X*(X.gcd Z) := by
    rw [←Nat.gcd_mul_left]
    exact Nat.dvd_gcd (by rwa [mul_assoc,←pow_two]) (dvd_mul_left _ _)
  rw [pow_two,←mul_assoc,←Nat.gcd_mul_left]
  exact Nat.dvd_gcd (by rwa [mul_right_comm]) (dvd_mul_left _ _)

theorem cross111 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ¬K∣(x+1)^2 := by
  let M := (t+1)/3
  obtain ⟨_,_,_,_,_,_,_,hcut⟩ := splitThree111 hx hxy hs hd ht hred h3 h9 hn
  change 2*((x+1).gcd (M-1))^2+1<M at hcut
  have hM : t+1=3*M := (large108 hx hxy hs hd ht hred h3 h9 hn).1
  have hdv : M-1∣2*K := by
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩
    · exact ⟨3,by omega⟩
    exact ⟨6,by omega⟩
  intro hk
  have := Nat.le_of_dvd (show 0<2*((x+1).gcd (M-1))^2 from
    Nat.mul_pos (by decide) (pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)) _))
    (cut111 (hdv.trans (mul_dvd_mul_left 2 hk)))
  omega

theorem shared111 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let B := (y+1)/(x+1)
    let W := (x+1).gcd (K^(x+1))
    let M := (t+1)/3
    let L := Nat.log 2 (8*(x+1)^3)
    W=(x+1).gcd K ∧ B.gcd K=W^2 ∧ W<3*Nat.log 2 M*L ∧ ¬K∣W^2 := by
  intro B W M L
  have hx' : 0<x+1 := by omega
  obtain ⟨hj,_,_,_⟩ := privatePrime107 hx hxy hs hd ht hred
  have hk : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hb : 0<B := Nat.div_pos (by omega) hx'
  obtain ⟨hw,hwX,he,hsup,hf⟩ := supportThree110 hx' hk
  have hnK := cross111 hx hxy hs hd ht hred h3 h9 hn
  have hv := (signs111 hx hxy hs hd ht hred hn hnK).1
  have hwk : W∣K := by
    apply (Nat.factorization_prime_le_iff_dvd hw.ne' hk.ne').mp
    intro p hp
    by_cases hpw : p∣W
    · have h := hv p hp (hsup p hp hpw)
      have := (Nat.factorization_prime_le_iff_dvd hw.ne' hx'.ne').mpr hwX p hp
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hpw]
    exact Nat.zero_le _
  have hge : W=(x+1).gcd K := Nat.dvd_antisymm (Nat.dvd_gcd hwX hwk)
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_pow_self K hx'.ne')))
  refine ⟨hge,?_,(sizeThree110 hx hxy hs hd ht hred h3 h9 hn).2 W hwX ?_,fun h =>
    hnK (h.trans (pow_dvd_pow_of_dvd hwX 2))⟩
  · rw [hge]
    apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left _ hb).ne'
      (pow_ne_zero _ (Nat.gcd_pos_of_pos_left _ hx').ne')
    ext p
    rw [Nat.factorization_gcd hb.ne' hk.ne',Nat.factorization_pow,Finsupp.smul_apply,
      smul_eq_mul,Nat.factorization_gcd hx'.ne' hk.ne',Finsupp.inf_apply,Finsupp.inf_apply]
    by_cases hp : p.Prime
    · by_cases hpk : p∣K
      · have := hv p hp hpk
        change min (B.factorization p) (K.factorization p)=2*(x+1).factorization p at this
        omega
      simp [Nat.factorization_eq_zero_of_not_dvd hpk]
    simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro p hp hpw
    have := hv p hp (hsup p hp hpw)
    omega

end Stage111
