import OddCenter107

/-! A prime in the reduced central shift which does not divide the endpoint shift. -/
namespace Stage107
open Stage95 Stage98 Stage106
set_option maxHeartbeats 1500000

def reduced107 (t J K : ℕ) : Prop :=
  (t=2*J ∧ J=K+1) ∨ (¬2∣t ∧ t=J ∧ J=K+2)

theorem privatePrime107 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K) :
    1<J ∧ J∣t ∧ K.Coprime J ∧ ∃ p : ℕ, p.Prime ∧ p∣K ∧ ¬p∣t+1 := by
  obtain ⟨t',_,q,_,he,hgt,_,_,_,_,hq,_,_,_,_,hdq⟩ := step106 hx hxy hs hd
  have ht' : t'=t := Nat.eq_of_mul_eq_mul_right (show 0<block95 x by unfold block95;positivity)
    (he.symm.trans ht)
  subst t'
  have hm := (denominator106 hx hxy).mp hd
  have h4 : 4≤t-2 := by
    have ha := hq.1.factorization_pos_of_dvd (by omega : x+1≠0) hq.2.1
    have h2 := (pow_dvd_pow _ (show 2≤2*(x+1).factorization q by omega)).trans hdq
    exact (Nat.pow_le_pow_left hq.1.two_le 2).trans (Nat.le_of_dvd (by omega) h2)
  have hext : ∃ p : ℕ, p.Prime ∧ p∣K ∧ p≠3 := by
    rcases hred with ⟨he,hj⟩|⟨ho,he,hj⟩
    · obtain ⟨p,r,hp,hr,hne,_,hpr⟩ :=
        multipleCenter107 (K:=K) hx hxy hs hm ht (by omega) (by omega)
      by_cases h : p=3
      · exact ⟨r,hr,(dvd_mul_left r p).trans hpr,by omega⟩
      exact ⟨p,hp,(dvd_mul_right p r).trans hpr,h⟩
    by_contra! h
    obtain ⟨n,hn,hn'⟩ := pureSupport98 (by omega : 1<K) h
    have := (oddCenter107 hx hxy hs hm ht ho hq Nat.prime_three hn (by omega)).2.2.1
    omega
  obtain ⟨p,hp,hpk,hne⟩ := hext
  have h3 (hh : p∣3) : False := hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hh)
  rcases hred with ⟨he,hj⟩|⟨ho,he,hj⟩
  · refine ⟨by omega,by rw [he];exact dvd_mul_left _ _,by rw [hj];simp,p,hp,hpk,?_⟩
    rw [show t+1=2*K+3 by omega]
    exact fun h => h3 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpk 2)).mp h)
  refine ⟨by omega,by rw [he],?_,p,hp,hpk,?_⟩
  · rw [hj,Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  rw [show t+1=K+3 by omega]
  exact fun h => h3 ((Nat.dvd_add_right hpk).mp h)
end Stage107
