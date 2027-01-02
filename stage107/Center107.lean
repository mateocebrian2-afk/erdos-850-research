import PlusPowers107
import Step106

/-! The central multiplier cannot share a power base with the reduced even step. -/
namespace Stage107
open Stage95 Stage96 Stage98 Stage106
set_option maxHeartbeats 1500000

theorem central107 {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x) :
    ∃ B, 1<B ∧ y+1=(x+1)*B ∧ 2*B+t=t*(x+1)^2+2 ∧
       (∀ p : ℕ, p.Prime → p∣B → p∣x+1) := by
  obtain ⟨B,hB⟩ := hm 1 (by decide)
  have h : 2*y=2*x+t*(x*(x+1)*(x+2)) := by unfold block95 at ht; omega
  refine ⟨B,Nat.lt_of_mul_lt_mul_left (show (x+1)*1<(x+1)*B by omega),hB,?_,?_⟩
  · apply Nat.mul_left_cancel (show 0<x+1 by omega)
    linarith only [h,hB]
  intro p hp hd
  exact (hs 1 (by decide) p hp).mpr (by rw [hB];exact dvd_mul_of_dvd_right hd _)

theorem dependentCenter107 {x y t q a b : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ht : 2*(y-x)=t*block95 x)
    (hq : 1<q) (ha : 0<a) (hb : 0<b)
    (he : t=2*(q^a+1)) (hB : y+1=(x+1)*q^b) : False := by
  have h : 2*y=2*x+t*(x*(x+1)*(x+2)) := by unfold block95 at ht; omega
  rw [he] at h
  have heq : q^b+q^a=(q^a+1)*(x+1)^2 := by
    apply Nat.mul_left_cancel (show 0<x+1 by omega)
    linarith only [h,hB]
  have hv := sameBaseStep107 hq ha hb heq
  rw [←hv] at heq
  have hu : q^b=(x+1)^4 := by linarith only [heq]
  apply rankTwo98 hx hxy hs (by decide : 1≤2) (by decide : 0<5) (by decide : 0<1)
  rw [pow_one,hB,hu]
  ring

theorem multipleCenter107 {x y t K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x) (hT : t=2*(K+1)) (hk : 0<K) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣(y+1)/(x+1) ∧ p*q∣K := by
  obtain ⟨B,hb,hB,he,hsup⟩ := central107 hx hxy hs hm ht
  rw [hT] at he
  have heq : B+K=(K+1)*(x+1)^2 := by linarith only [he]
  have hdiv (p : ℕ) (hp : p.Prime) (hd : p∣B) : p∣K := by
    apply (Nat.dvd_add_right hd).mp
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_pow (hsup p hp hd) (by decide)) _
  obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd (by omega : B≠1)
  have hpk := hdiv p hp hpb
  by_cases H : ∃ q : ℕ, q.Prime ∧ p≠q ∧ q∣K
  · obtain ⟨q,hq,hne,hqk⟩ := H
    exact ⟨p,q,hp,hq,hne,by rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)];exact hpb,
      ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpk hqk⟩
  have H' (q : ℕ) (hq : q.Prime) (hd : q∣K) : q=p := by
    by_contra hn
    exact H ⟨q,hq,Ne.symm hn,hd⟩
  obtain ⟨a,ha,ha'⟩ := pureSupport98 (hp.one_lt.trans_le (Nat.le_of_dvd hk hpk)) H'
  obtain ⟨b,hb',hb''⟩ := pureSupport98 hb (fun q hq hd => H' q hq (hdiv q hq hd))
  exfalso
  exact dependentCenter107 hx hxy hs ht hp.one_lt ha hb' (by rwa [←ha']) (by rwa [←hb''])
end Stage107
