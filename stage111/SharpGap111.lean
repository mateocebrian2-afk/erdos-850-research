import StrictGap111

/-! The cubic obstruction propagates through the common slope of the
primes at which the central multiplier has smaller valuation than K. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2600000


theorem sharpThree111 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    {p : ℕ} (hp : p.Prime) (hpk : p∣K)
    (hlo : ((y+1)/(x+1)).factorization p<K.factorization p) :
    3*(x+1).factorization p<K.factorization p := by
  let B := (y+1)/(x+1)
  change B.factorization p<K.factorization p at hlo
  have hnK := cross111 hx hxy hs hd ht hred h3 h9 hn
  obtain ⟨hv,hsign⟩ := signs111 hx hxy hs hd ht hred hn hnK
  have hvp : B.factorization p=2*(x+1).factorization p := by
    have hh := hv p hp hpk
    change min (B.factorization p) _=_ at hh
    rwa [min_eq_left hlo.le] at hh
  have hx' : 0<x+1 := by omega
  have hk : 0<K := by
    obtain ⟨hm,_,h10,_⟩ := large108 hx hxy hs hd ht hred h3 h9 hn
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  by_contra! hsmall
  apply strictThree111 hx hxy hs hd ht hred h3 h9 hn
  apply (Nat.factorization_prime_le_iff_dvd hk.ne'
    (pow_ne_zero _ (Nat.gcd_pos_of_pos_left K hx').ne')).mp
  intro q hq
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_gcd hx'.ne' hk.ne',Finsupp.inf_apply]
  by_cases hqk : q∣K
  · have hvq := hv q hq hqk
    change min (B.factorization q) _=_ at hvq
    by_cases hqlo : B.factorization q<K.factorization q
    · by_cases hpq : p=q
      · subst q;omega
      have h33 : p≠3 ∧ q≠3 := by
        rcases hsign with ⟨hhi,haway⟩|⟨_,haway⟩
        · change K.factorization 3<B.factorization 3 at hhi
          exact ⟨fun h => by rw [h] at hlo;omega,fun h => by rw [h] at hqlo;omega⟩
        exfalso
        have hp3 : p=3 := by
          by_contra h
          exact (haway p hp hpk h).not_gt hlo
        have hq3 : q=3 := by
          by_contra h
          exact (haway q hq hqk h).not_gt hqlo
        exact hpq (hp3.trans hq3.symm)
      have hdet : B.factorization p*K.factorization q=B.factorization q*K.factorization p := by
        by_contra h
        apply hn
        intro i j k l m n r s u v w z he
        exact minorSymbol107 hx hxy hs hd ht hred hp hq hpk hqk h33.1 h33.2 h he
      rw [min_eq_left hqlo.le] at hvq
      rw [hvp,hvq] at hdet
      have hxp : 0<(x+1).factorization p := by omega
      have he : K.factorization q≤3*(x+1).factorization q := by
        apply Nat.le_of_mul_le_mul_left _ (show 0<2*(x+1).factorization p by positivity)
        linarith only [hdet,Nat.mul_le_mul_left ((x+1).factorization q) hsmall]
      omega
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hqk]
  exact Nat.zero_le _

end Stage111
