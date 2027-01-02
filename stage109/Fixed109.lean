import EvenSingle109
import CheckedThree109

/-! Termwise divisibility and a dependence force an unchanged central prime. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2300000

theorem fixed109 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣K ∧ (y+1).factorization p=(x+1).factorization p := by
  by_cases h3 : 3∣x+1
  · obtain ⟨p,hp,hpx,hpk⟩ : ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣K := by
      by_cases hk3 : 3∣K
      · by_cases h9 : 9∣K
        · obtain ⟨p,hp,hpx,hpk,_,_⟩ := unchangedThree109 hx hxy hs hd ht hred h3 h9 hn
          exact ⟨p,hp,hpx,hpk⟩
        exact singleEscape109 hx hxy hs hd ht hred h3 hk3 h9 hn
      exact ⟨3,Nat.prime_three,h3,hk3⟩
    obtain ⟨B,hb,hB,heb,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
    obtain ⟨s,hbs⟩ : ∃ s : ℕ, s*B+K=J*(x+1)^2 := by
      rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
      · rw [h] at heb
        exact ⟨1,by linarith only [heb,h']⟩
      rw [h] at heb
      exact ⟨2,by omega⟩
    have hpb : ¬p∣B := by
      intro h
      apply hpk
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right h s)).mp
      rw [hbs]
      exact dvd_mul_of_dvd_right (dvd_pow hpx (by decide)) _
    refine ⟨p,hp,hpx,hpk,?_⟩
    rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpb,add_zero]
  exact fixedSmallK108 hx hxy hs hd ht hred h3 hn

theorem newPrime109 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : monotone106 x y) (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hk : ∀ p : ℕ, p.Prime → p∣x+1 → p∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x := by
  apply outside108 hxy hm
  intro hs
  obtain ⟨p,hp,hpx,hpk,_⟩ := fixed109 hx hxy hs ((denominator106 hx hxy).mpr hm) ht hred hn
  exact hpk (hk p hp hpx)
end Stage109
