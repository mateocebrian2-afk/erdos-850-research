import MainSmallK108

/-! Outside 3, a nontrivial relation forces a central prime with unchanged
multiplicity. Only prime support containment is needed for the converse. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2000000

theorem fixedSmallK108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : ¬3∣x+1)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣K ∧ (y+1).factorization p=(x+1).factorization p := by
  obtain ⟨B,hb,hB,he,hpr⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  have heq : ∃ s : ℕ, s*B+K=(K+s)*(x+1)^2 := by
    rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
    · rw [h,h'] at he
      exact ⟨1,by linarith only [he]⟩
    rw [h,h'] at he
    exact ⟨2,by omega⟩
  obtain ⟨s,h⟩ := heq
  have hsup (p : ℕ) (hp : p.Prime) (hb' : p∣B) : p∣K := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hb' s)).mp
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_pow (hpr p hp hb') (by decide)) _
  by_contra! hne
  have hall (p : ℕ) (hp : p.Prime) (hpX : p∣x+1) : p∣K := by
    by_contra hpk
    apply hne p hp hpX hpk
    rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (mt (hsup p hp) hpk),add_zero]
  obtain ⟨_,q,_,_,_,_,_,hq,_⟩ := noLoss106 hx hxy hs hd
  have hq3 : q≠3 := by rintro rfl;exact h3 hq.2.1
  have hqk := hall q hq.1 hq.2.1
  have hqv := (threshold107 hx hxy hs hd ht hred hn hq hq3 hq.1 hqk hq3).1
  have hqa := hq.1.factorization_pos_of_dvd (by omega : x+1≠0) hq.2.1
  apply rankTwo98 hx hxy hs (by decide : 1≤2)
    (show 0<(x+1).factorization q+B.factorization q by omega) hqa
  apply Nat.factorization_inj (pow_ne_zero _ (by omega : x+1≠0)) (pow_ne_zero _ (by omega : y+1≠0))
  ext p
  rw [hB,Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  by_cases hp : p.Prime
  · by_cases hpX : p∣x+1
    · have hp3 : p≠3 := by rintro rfl;exact h3 hpX
      have hpk := hall p hp hpX
      have hpv := (threshold107 hx hxy hs hd ht hred hn hq hq3 hp hpk hp3).1
      have hdet : B.factorization p*K.factorization q=B.factorization q*K.factorization p := by
        by_contra hh
        apply hn
        intro i j k l m n i' j' k' l' m' n' he'
        apply minorSymbol107 hx hxy hs hd ht hred hp hq.1 hpk hqk hp3 hq3 _ he'
        rwa [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
      rw [hpv,hqv] at hdet
      linarith only [hdet]
    rw [Nat.factorization_eq_zero_of_not_dvd hpX,
      Nat.factorization_eq_zero_of_not_dvd (mt (hpr p hp) hpX)]
    ring
  rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]
  ring

end Stage108
