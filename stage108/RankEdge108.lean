import EscapeEdge108
import Threshold107

/-! A rank-five relation and E | AC force an unchanged central prime.
All primes with increased central multiplicity rise beyond six. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2300000

private theorem fixedEdge108 {X B : ℕ} (hX : 0<X) (hB : 0<B)
    (hv : ¬ X^3∣2*(X*B))
    (hr : ∀ p : ℕ, p.Prime → p∣B → 6*X.factorization p < (X*B).factorization p) :
    ∃ p : ℕ, p.Prime ∧ p∣X ∧ ¬p∣B ∧ (X*B).factorization p=X.factorization p := by
  by_contra hn
  apply hv
  apply dvd_mul_of_dvd_right
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hd : p∣B
    · have := hr p hp hd
      omega
    rw [Nat.factorization_mul hX.ne' hB.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,add_zero]
    have hpx : ¬p∣X := fun h => hn ⟨p,hp,h,hd,by
      rw [Nat.factorization_mul hX.ne' hB.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,add_zero]⟩
    rw [Nat.factorization_eq_zero_of_not_dvd hpx]
    omega
  rw [Nat.factorization_eq_zero_of_not_prime X hp]
  omega

theorem rankEdge108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hdiv : t+1∣(y/x)*((y+2)/(x+2))) :
    (∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣(y+1)/(x+1) ∧ (y+1).factorization p=(x+1).factorization p) ∧
    ∀ p : ℕ, p.Prime → p∣(y+1)/(x+1) →
      p≠3 ∧ K.factorization p=2*(x+1).factorization p ∧ rise106 x y 1 p 6 := by
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨B,hB,hb,he,hsB⟩ := central107 hx hxy hs hm ht
  have hbk (p : ℕ) (hp : p.Prime) (hdp : p∣B) : p∣K := by
    have hh := hsB p hp hdp
    rcases hred with ⟨h,h'⟩|⟨h0,h,h'⟩
    · rw [h] at he
      have hh' : B+K=J*(x+1)^2 := by linarith only [he,h']
      apply (Nat.dvd_add_right hdp).mp
      rw [hh']
      exact dvd_mul_of_dvd_right (dvd_pow hh (by decide)) _
    rw [h] at he
    have hh' : 2*B+K=J*(x+1)^2 := by omega
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hdp 2)).mp
    rw [hh']
    exact dvd_mul_of_dvd_right (dvd_pow hh (by decide)) _
  have h3 : ¬3∣B := by
    intro hd3
    have hx3 := hsB 3 Nat.prime_three hd3
    have hK := hbk 3 Nat.prime_three hd3
    have he3 : 3∣t+1 := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
    rcases Nat.prime_three.dvd_mul.mp (he3.trans hdiv) with h|h
    · have hpy := h.trans (Nat.div_dvd_of_dvd (show x∣y from hm 0 (by decide)))
      have := (hs 0 (by decide) 3 Nat.prime_three).mpr hpy
      omega
    have hpy := h.trans (Nat.div_dvd_of_dvd (hm 2 (by decide)))
    have := (hs 2 (by decide) 3 Nat.prime_three).mpr hpy
    omega
  obtain ⟨_,q,_,_,_,_,_,hq,_⟩ := noLoss106 hx hxy hs hd
  have hq3 : q≠3 := by
    rintro rfl
    have hv := hq.2.2
    rw [hb,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h3] at hv
    omega
  have hhigh (p : ℕ) (hp : p.Prime) (hpb : p∣B) :
      p≠3 ∧ K.factorization p=2*(x+1).factorization p ∧ rise106 x y 1 p 6 := by
    have hp3 : p≠3 := fun h => h3 (h ▸ hpb)
    exact ⟨hp3,threshold107 hx hxy hs hd ht hred hn hq hq3 hp (hbk p hp hpb) hp3⟩
  have hh : (y+1)/(x+1)=B := by rw [hb,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  rw [hh]
  refine ⟨?_,hhigh⟩
  have hv := escapeEdge108 hx hxy hs hd ht hdiv
  rw [hb] at hv ⊢
  apply fixedEdge108 (by omega) (by omega) hv
  intro p hp hpb
  rw [←hb]
  exact (hhigh p hp hpb).2.2.2.2

theorem fullRankEdge108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hdiv : t+1∣(y/x)*((y+2)/(x+2))) (hc : (x+1)^2∣y+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J := by
  by_contra hn
  obtain ⟨p,_,hp,hnp,_⟩ := (rankEdge108 hx hxy hs hd ht hred hn hdiv).1
  apply hnp
  apply dvd_trans hp
  apply Nat.dvd_of_mul_dvd_mul_left (show 0<x+1 by omega)
  rw [Nat.mul_div_cancel' (((denominator106 hx hxy).mp hd) 1 (by decide)),←pow_two]
  exact hc

end Stage108
