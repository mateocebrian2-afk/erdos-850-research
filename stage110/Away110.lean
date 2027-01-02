import SizeThree110
import Fixed109

/-! When 3 is absent from one of X,K, all common primes are high. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2300000

theorem away110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) (h3 : ¬3∣x+1 ∨ ¬3∣K) :
    let W := (x+1).gcd (K^(x+1))
    1<W ∧ K=3^(K.factorization 3)*W^2 ∧ W^4∣(y+1)/(x+1) := by
  intro W
  let X := x+1
  obtain ⟨_,_,_,_,_,_,hle⟩ := privatePrime107 hx hxy hs hd ht hred
  have hk : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hX : 0<X := by unfold X;omega
  obtain ⟨hw,hdw,hprod,hsW,hf⟩ := supportThree110 hX hk
  let F := X/W
  change W*F=X at hprod
  change 0<W at hw
  change F.Coprime K at hf
  have hf0 : 0<F := Nat.pos_of_mul_pos_left (a:=W) (by omega)
  obtain ⟨B,hb,hB,he,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  obtain ⟨_,q,_,_,_,_,_,hq,_⟩ := noLoss106 hx hxy hs hd
  have hqk : q∣K := by
    have hv := hq.2.2
    rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hv
    have ha := hq.1.factorization_pos_of_dvd (by omega : x+1≠0) hq.2.1
    have hqb := Nat.dvd_of_factorization_pos (show B.factorization q≠0 by omega)
    obtain ⟨s,hs'⟩ : ∃ s : ℕ, s*B+K=J*(x+1)^2 := by
      rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
      · rw [h] at he
        exact ⟨1,by linarith only [he,h']⟩
      rw [h] at he
      exact ⟨2,by omega⟩
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hqb s)).mp
    rw [hs']
    exact dvd_mul_of_dvd_right (dvd_pow hq.2.1 (by decide)) _
  have hq3 : q≠3 := by rintro rfl;have := hq.2.1;omega
  have heW (p : ℕ) (hp : p.Prime) (hpk : p∣K) :
      W.factorization p=(x+1).factorization p := by
    have hpf : ¬p∣F := by
      intro h
      have hh := Nat.dvd_gcd h hpk
      rw [hf.gcd_eq_one] at hh
      exact hp.not_dvd_one hh
    change W.factorization p=X.factorization p
    rw [←hprod,Nat.factorization_mul hw.ne' hf0.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpf,add_zero]
  have hw3 : ¬3∣W := by
    intro h
    exact h3.elim (fun h' => h' (h.trans hdw)) (fun h' => h' (hsW 3 Nat.prime_three h))
  have hqw := hq.1.factorization_pos_of_dvd (by omega : x+1≠0) hq.2.1
  rw [←heW q hq.1 hqk] at hqw
  refine ⟨hq.1.one_lt.trans_le (Nat.le_of_dvd hw (Nat.dvd_of_factorization_pos hqw.ne')),?_,?_⟩
  · have hn' : 0<K/3^(K.factorization 3) := Nat.ordCompl_pos 3 hk.ne'
    have hh : K/3^(K.factorization 3)=W^2 := by
      apply Nat.factorization_inj hn'.ne' (pow_ne_zero _ hw.ne')
      ext p
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_ordCompl]
      by_cases hp : p.Prime
      · by_cases hp3 : p=3
        · subst p
          rw [Finsupp.erase_same,Nat.factorization_eq_zero_of_not_dvd hw3,mul_zero]
        rw [Finsupp.erase_ne hp3]
        by_cases hpk : p∣K
        · rw [heW p hp hpk,(threshold107 hx hxy hs hd ht hred hn hq hq3 hp hpk hp3).1]
        rw [Nat.factorization_eq_zero_of_not_dvd hpk,
          Nat.factorization_eq_zero_of_not_dvd (mt (hsW p hp) hpk),mul_zero]
      rw [Finsupp.erase_ne (show p≠3 by rintro rfl;exact hp Nat.prime_three),
        Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp,mul_zero]
    rw [←hh]
    exact (Nat.ordProj_mul_ordCompl_eq_self K 3).symm
  rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  apply (Nat.factorization_le_iff_dvd (by positivity) (by omega)).mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hpw : p∣W
    · have hpk := hsW p hp hpw
      have hp3 : p≠3 := by rintro rfl;exact hw3 hpw
      have hv := (threshold107 hx hxy hs hd ht hred hn hq hq3 hp hpk hp3).2.2.2
      rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hv
      rw [heW p hp hpk]
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hpw,mul_zero]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ hp,mul_zero]
  exact Nat.zero_le _
end Stage110
