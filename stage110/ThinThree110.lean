import SizeThree110
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2200000

/-- If one high prime is away from 3, then the entire part of the central
step away from 3 is the square of a small divisor of X. -/
theorem thinThree110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    {q : ℕ} (hq : rise106 x y 1 q 6) (hq3 : q≠3) :
    let M := (t+1)/3
    let L := Nat.log 2 (8*(x+1)^3)
    ∃ G : ℕ, G∣x+1 ∧ 1<G ∧ G<3*Nat.log 2 M*L ∧
      K=3^(K.factorization 3)*G^2 ∧
      (∀ p : ℕ, p.Prime → p∣G → rise106 x y 1 p 6) := by
  intro M L
  let X := x+1
  let N := K/3^(K.factorization 3)
  let G := X.gcd N
  have hK : 0<K := by
    obtain ⟨_,_,_,p,hp,hpk,hpe⟩ := privatePrime107 hx hxy hs hd ht hred
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hX : 0<X := by dsimp [X];omega
  have hN : 0<N := Nat.ordCompl_pos 3 hK.ne'
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ hX
  have hn3 : ¬3∣N := Nat.not_dvd_ordCompl Nat.prime_three hK.ne'
  have hnk : N∣K := Nat.ordCompl_dvd K 3
  have hval (p : ℕ) (hp : p.Prime) (hpn : p∣N) :
      N.factorization p=2*X.factorization p ∧ rise106 x y 1 p 6 := by
    have hp3 : p≠3 := by rintro rfl;exact hn3 hpn
    have hh := threshold107 hx hxy hs hd ht hred hn hq hq3 hp (hpn.trans hnk) hp3
    have hv : N.factorization p=K.factorization p := by
      have hh' : N.factorization=K.factorization.erase 3 := Nat.factorization_ordCompl K 3
      rw [hh',Finsupp.erase_ne hp3]
    rw [hv]
    exact hh
  have he : N=G^2 := by
    apply Nat.factorization_inj hN.ne' (pow_ne_zero _ hg.ne')
    ext p
    unfold G
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      Nat.factorization_gcd hX.ne' hN.ne',Finsupp.inf_apply]
    by_cases hp : p.Prime
    · by_cases hpn : p∣N
      · rw [(hval p hp hpn).1]
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hpn]
      omega
    rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    omega
  have hgx : G∣X := Nat.gcd_dvd_left _ _
  have hr (p : ℕ) (hp : p.Prime) (hpg : p∣G) : rise106 x y 1 p 6 :=
    (hval p hp (hpg.trans (Nat.gcd_dvd_right _ _))).2
  refine ⟨G,hgx,?_,?_,?_,hr⟩
  · obtain ⟨_,_,_,p,hp,hpk,hpe⟩ := privatePrime107 hx hxy hs hd ht hred
    have hp3 : p≠3 := by rintro rfl;rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
    have hpn : p∣N := Nat.dvd_ordCompl_of_dvd_not_dvd hpk
      (mt (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Ne.symm hp3))
    exact hp.one_lt.trans_le (Nat.le_of_dvd hg (hp.dvd_of_dvd_pow (by rwa [←he] : p∣G^2)))
  · apply (sizeThree110 hx hxy hs hd ht hred h3 h9 hn).2 G hgx
    intro p hp hpg
    obtain ⟨B,hb,hb',_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
    have hv := (hr p hp hpg).2.2
    rw [hb',Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hv
    rw [hb',Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
    omega
  rw [←he]
  exact (Nat.ordProj_mul_ordCompl_eq_self K 3).symm
end Stage110
