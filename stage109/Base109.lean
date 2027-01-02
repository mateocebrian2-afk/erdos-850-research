import Cost108

/-! When 3 occurs exactly once in K and divides X, remove it from both
central factors. The remaining factors have a common power base. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2000000

theorem common109 {K B m n : ℕ} (hk : 0<K) (hkb : K<B)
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

theorem strip109 {x y t J K B k b : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hK : K=3*k) (hB : B=3*b) (hk3 : ¬3∣k) (hb3 : ¬3∣b)
    (hk : 0<k) (hkb : k<b) (hb : B=(y+1)/(x+1))
    (hsup : ∀ p : ℕ, p.Prime → p∣b → p∣k)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) B K J) :
    ∃ q a c : ℕ, 1<q ∧ 0<a ∧ a<c ∧ k=q^a ∧ b=q^c := by
  obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  have hpk := hsup p hp hpb
  have hp3 : p≠3 := by rintro rfl;exact hb3 hpb
  have hv (l : ℕ) (hl : l.Prime) (hl3 : l≠3) (z : ℕ) (hz : 0<z) :
      (3*z).factorization l=z.factorization l := by
    rw [Nat.factorization_mul (by decide : (3:ℕ)≠0) hz.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp hl3),zero_add]
  apply common109 hk hkb (hp.factorization_pos_of_dvd (by omega : b≠0) hpb)
    (hp.factorization_pos_of_dvd hk.ne' hpk)
  apply Nat.factorization_inj (pow_ne_zero _ hk.ne') (pow_ne_zero _ (by omega : b≠0))
  ext r
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hr : r.Prime
  · by_cases hrk : r∣k
    · have hr3 : r≠3 := by rintro rfl;exact hk3 hrk
      by_contra hne
      apply hn
      intro i j k' l m n i' j' k'' l' m' n' he'
      rw [hb] at he'
      apply minorSymbol107 hx hxy hs hd ht hred hp hr (show p∣K by rw [hK];exact dvd_mul_of_dvd_right hpk _)
        (show r∣K by rw [hK];exact dvd_mul_of_dvd_right hrk _) hp3 hr3 _ he'
      rw [←hb,hB,hK,hv p hp hp3 b (by omega),hv r hr hr3 b (by omega),
        hv p hp hp3 k hk,hv r hr hr3 k hk,mul_comm (b.factorization r)]
      exact hne
    rw [Nat.factorization_eq_zero_of_not_dvd hrk,
      Nat.factorization_eq_zero_of_not_dvd (mt (hsup r hr) hrk),mul_zero,mul_zero]
  rw [Nat.factorization_eq_zero_of_not_prime _ hr,Nat.factorization_eq_zero_of_not_prime _ hr,
    mul_zero,mul_zero]
end Stage109
