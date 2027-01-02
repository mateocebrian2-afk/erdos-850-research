import SizeThree110

/-! Exact comparison of the two central valuations, including the prime 3. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

theorem balance111 {X B J K s p : ℕ} (hx : 0<X) (hb : 0<B)
    (hj : 0<J) (hk : 0<K) (hc : K.Coprime J)
    (hjs : J=K+s) (he : s*B+K=J*X^2) (hp : p.Prime) (hd : p∣K) :
    min (B.factorization p) (K.factorization p) =
      min (2*X.factorization p) (K.factorization p) ∧
    (K.factorization p < B.factorization p → K.factorization p=2*X.factorization p) := by
  have hn : ¬p∣J := by
    intro hh
    have := Nat.dvd_gcd hd hh
    rw [hc.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have hns : ¬p∣s := by intro hh; apply hn; rw [hjs];exact dvd_add hd hh
  have hs : 0<s := Nat.pos_of_ne_zero (fun h => hns (h.symm ▸ dvd_zero p))
  have hf : (J*X^2).factorization p=2*X.factorization p := by
    rw [Nat.factorization_mul hj.ne' (by positivity),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,zero_add]
  have hg : (s*B).factorization p=B.factorization p := by
    rw [Nat.factorization_mul hs.ne' hb.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hns,zero_add]
  have hh (n : ℕ) (h : n≤K.factorization p) : n≤B.factorization p ↔ n≤2*X.factorization p := by
    rw [←hf,←hg,←hp.pow_dvd_iff_le_factorization (by positivity),
      ←hp.pow_dvd_iff_le_factorization (by positivity),←he,
      Nat.dvd_add_left ((hp.pow_dvd_iff_le_factorization hk.ne').mpr h)]
  have heq : min (B.factorization p) (K.factorization p) =
      min (2*X.factorization p) (K.factorization p) :=
    le_antisymm (le_min ((hh _ (min_le_right _ _)).mp (min_le_left _ _)) (min_le_right _ _))
      (le_min ((hh _ (min_le_right _ _)).mpr (min_le_left _ _)) (min_le_right _ _))
  refine ⟨heq, fun h => ?_⟩
  have h1 : p^(K.factorization p+1)∣s*B := by
    rw [hp.pow_dvd_iff_le_factorization (by positivity),hg]
    exact h
  have h2 : ¬p^(K.factorization p+1)∣J*X^2 := by
    rw [←he,Nat.dvd_add_right h1]
    exact Nat.pow_succ_factorization_not_dvd hk.ne' hp
  rw [hp.pow_dvd_iff_le_factorization (by positivity),hf] at h2
  omega

theorem signs111 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J)
    (hnk : ¬K∣(x+1)^2) :
    let B := (y+1)/(x+1)
    (∀ p : ℕ, p.Prime → p∣K →
      min (B.factorization p) (K.factorization p)=2*(x+1).factorization p) ∧
    ((K.factorization 3 < B.factorization 3 ∧ ∀ p : ℕ, p.Prime → p∣K → p≠3 →
      B.factorization p < K.factorization p) ∨
     (B.factorization 3 < K.factorization 3 ∧ ∀ p : ℕ, p.Prime → p∣K → p≠3 →
      K.factorization p < B.factorization p)) := by
  obtain ⟨B,hb,hB,he,hpr⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  have hbe : (y+1)/(x+1)=B := by rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  rw [hbe]
  dsimp only
  obtain ⟨hj,_,hc,_⟩ := privatePrime107 hx hxy hs hd ht hred
  have hk : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  obtain ⟨s,hjs,heq⟩ : ∃ s : ℕ, J=K+s ∧ s*B+K=J*(x+1)^2 := by
    rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
    · rw [h] at he
      exact ⟨1,h',by linarith only [he,h']⟩
    rw [h] at he
    exact ⟨2,h',by omega⟩
  have bal := @balance111 (x+1) B J K s
  have hbal (p : ℕ) (hp : p.Prime) (hpk : p∣K) :=
    @bal p (by omega) (by omega) (by omega) hk hc hjs heq hp hpk
  have hdet (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpk : p∣K) (hqk : q∣K)
      (hp3 : p≠3) (hq3 : q≠3) :
      B.factorization p*K.factorization q=B.factorization q*K.factorization p := by
    by_contra hne
    apply hn
    intro i j k l m n r s u v w z h
    apply minorSymbol107 hx hxy hs hd ht hred hp hq hpk hqk hp3 hq3 _ h
    rwa [hbe]
  obtain ⟨p,hp,hpk,hplt⟩ : ∃ p : ℕ, p.Prime ∧ p∣K ∧ B.factorization p<K.factorization p := by
    by_contra! h
    apply hnk
    apply (Nat.factorization_prime_le_iff_dvd hk.ne' (by positivity)).mp
    intro p hp
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases hpk : p∣K
    · have := (hbal p hp hpk).1
      have := h p hp hpk
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hpk]
    exact Nat.zero_le _
  obtain ⟨_,q,_,_,_,_,_,hq,_⟩ := noLoss106 hx hxy hs hd
  have hqX := hq.2.1
  have hdq := hq.2.2
  rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hdq
  have hqb := (hq.1.dvd_iff_one_le_factorization (by omega : B≠0)).mpr (by omega)
  have hqk : q∣K := by
    have h := dvd_mul_of_dvd_right (dvd_pow hqX (by decide : 2≠0)) J
    rw [←heq] at h
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hqb _)).mp h
  have hqgt : K.factorization q<B.factorization q := by
    have := (hbal q hq.1 hqk).1
    omega
  have less (hp3 : p≠3) (r : ℕ) (hr : r.Prime) (hrk : r∣K) (hr3 : r≠3) :
      B.factorization r<K.factorization r := by
    have hu := Nat.mul_lt_mul_of_pos_right hplt (hr.factorization_pos_of_dvd hk.ne' hrk)
    rw [hdet p r hp hr hpk hrk hp3 hr3,mul_comm (K.factorization p)] at hu
    exact Nat.lt_of_mul_lt_mul_right hu
  have more (hq3 : q≠3) (r : ℕ) (hr : r.Prime) (hrk : r∣K) (hr3 : r≠3) :
      K.factorization r<B.factorization r := by
    have hu := Nat.mul_lt_mul_of_pos_right hqgt (hr.factorization_pos_of_dvd hk.ne' hrk)
    rw [hdet q r hq.1 hr hqk hrk hq3 hr3,mul_comm (K.factorization q)] at hu
    exact Nat.lt_of_mul_lt_mul_right hu
  have dich : (K.factorization 3 < B.factorization 3 ∧ ∀ r : ℕ, r.Prime → r∣K → r≠3 →
      B.factorization r < K.factorization r) ∨
     (B.factorization 3 < K.factorization 3 ∧ ∀ r : ℕ, r.Prime → r∣K → r≠3 →
      K.factorization r < B.factorization r) := by
    by_cases hp3 : p=3
    · have hq3 : q≠3 := by intro hh;rw [hh] at hqgt;rw [hp3] at hplt;omega
      exact Or.inr ⟨hp3 ▸ hplt,more hq3⟩
    have hq3 : q=3 := by by_contra hnq;exact (less hp3 q hq.1 hqk hnq).not_ge hqgt.le
    exact Or.inl ⟨hq3 ▸ hqgt,less hp3⟩
  refine ⟨fun r hr hrk => ?_,dich⟩
  obtain ⟨h1,h2⟩ := hbal r hr hrk
  have hne : B.factorization r≠K.factorization r := by
    rcases dich with ⟨hh,h'⟩|⟨hh,h'⟩ <;> by_cases he' : r=3
    · rw [he'];omega
    · exact (h' r hr hrk he').ne
    · rw [he'];omega
    · exact (h' r hr hrk he').ne'
  omega

end Stage111
