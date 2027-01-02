import Threshold107

/-! Any dependence away from three forces a single common base. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 1700000

private theorem commOdd108 {K B m n : ℕ} (hk : 0<K) (hkb : K<B)
    (hm : 0<m) (hn : 0<n) (he : K^m=B^n) :
    ∃ q a b : ℕ, 1<q ∧ 0<a ∧ a<b ∧ K=q^a ∧ B=q^b := by
  have hg := Nat.gcd_pos_of_pos_left n hm
  have ha := Nat.div_pos (Nat.gcd_le_left n hm) hg
  have hb := Nat.div_pos (Nat.gcd_le_right m hn) hg
  have hh : K^(m/Nat.gcd m n)=B^(n/Nat.gcd m n) := by
    apply (Nat.pow_left_inj hg.ne').mp
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left m n),
      Nat.div_mul_cancel (Nat.gcd_dvd_right m n),he]
  obtain ⟨q,hq,eq,eb⟩ := commBase98 hk hkb ha hb (Nat.coprime_div_gcd_div_gcd hg) hh
  exact ⟨q,_,_,hq,hb,(Nat.pow_lt_pow_iff_right hq).mp (by rwa [←eq,←eb]),eq,eb⟩

theorem rankOdd108 {x y t K B : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hT : t=K+2) (ho : ¬2∣t) (h3 : ¬3∣K)
    (he : y+1=(x+1)*B)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) B K t) :
    ∃ q a b : ℕ, 1<q ∧ 0<a ∧ a<b ∧ K=q^a ∧ B=q^b := by
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨B',hb',he',hh,hp⟩ := central107 hx hxy hs hm ht
  have hBB := Nat.mul_left_cancel (show 0<x+1 by omega) (he'.symm.trans he)
  subst B'
  have heq : 2*B+K=(K+2)*(x+1)^2 := by rw [hT] at hh;omega
  have hk : 0<K := by omega
  have hkb : K<B := by
    have := Nat.mul_le_mul_left (K+2) (show 4≤(x+1)^2 by nlinarith)
    omega
  have hsup (p : ℕ) (hpr : p.Prime) (hdp : p∣B) : p∣K := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hdp 2)).mp
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_pow (hp p hpr hdp) (by decide)) _
  obtain ⟨p,hpr,hpb⟩ := Nat.exists_prime_and_dvd hb'.ne'
  have hpk := hsup p hpr hpb
  apply commOdd108 hk hkb (hpr.factorization_pos_of_dvd (by omega : B≠0) hpb)
    (hpr.factorization_pos_of_dvd hk.ne' hpk)
  apply Nat.factorization_inj (pow_ne_zero _ hk.ne') (pow_ne_zero _ (by omega : B≠0))
  ext r
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hr : r.Prime
  · by_cases hrk : r∣K
    · by_contra hne
      apply hn
      intro i j k l m n i' j' k' l' m' n' h
      have hb : (y+1)/(x+1)=B := by rw [he,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
      rw [←hb] at h
      apply minorSymbol107 hx hxy hs hd ht (Or.inr ⟨ho,rfl,hT⟩ : reduced107 t t K)
        hpr hr hpk hrk (by rintro rfl;exact h3 hpk) (by rintro rfl;exact h3 hrk) _ h
      rw [hb,mul_comm (B.factorization r)]
      exact hne
    rw [Nat.factorization_eq_zero_of_not_dvd hrk,
      Nat.factorization_eq_zero_of_not_dvd (mt (hsup r hr) hrk),mul_zero,mul_zero]
  rw [Nat.factorization_eq_zero_of_not_prime _ hr,Nat.factorization_eq_zero_of_not_prime _ hr,
    mul_zero,mul_zero]

end Stage108
