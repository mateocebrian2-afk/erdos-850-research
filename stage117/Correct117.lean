import Neutral117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem correct117 {A L B q p b n t : ℕ} (hA : 0<A) (hL : supported114 A L)
    (hpL : ¬p∣L) (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hqb : q∣B) (hb : rate117 A p q ≤ b)
    (hs : supported114 B n) (hf : ∀ a : ℕ, q^a∣L → q^a∣n)
    (ht : n ≡ t [MOD p^(n.factorization p+b)]) (k : ℕ) :
    ∃ r : ℕ, supported114 B r ∧ r ≡ n [MOD L] ∧ r ≡ t [MOD p^k] := by
  let e := n.factorization p
  let a := q^(stride117 A p)
  let S := (outside116 A p)^L
  let b' := rate117 A p q
  have hn : p^e∣n := Nat.ordProj_dvd n p
  have hdt : p^e∣t := (ht.dvd_iff (pow_dvd_pow p (Nat.le_add_right e b))).mp hn
  have hh : n/p^e+0 ≡ t/p^e [MOD p^b'] := by
    rw [add_zero]
    apply Nat.ModEq.mul_left_cancel' (pow_pos hp.pos e).ne'
    rw [Nat.mul_div_cancel' hn,Nat.mul_div_cancel' hdt,←pow_add]
    exact ht.of_dvd (pow_dvd_pow _ (Nat.add_le_add_left hb e))
  obtain ⟨ha,hb',h2,hpa,h1,he⟩ := rateSpec117 hA hp hq hne
  have hpS : ¬p∣S := fun h => Nat.not_dvd_ordCompl hp hA.ne' (hp.dvd_of_dvd_pow h)
  obtain ⟨j,_,hj⟩ := digitProbe113 hp ha hb' h2 hpa h1 he hpS
    (Nat.not_dvd_ordCompl hp hs.1.ne') hh k 0
  rw [add_zero] at hj
  refine ⟨n*a^(S*j),?_,neutral117 hA hL hpL hq hf j,?_⟩
  · unfold a
    rw [←pow_mul]
    exact extend117 hs hq.pos hqb _
  have hx := hj.mul_left' (p^e)
  rw [←mul_assoc,Nat.mul_div_cancel' hn,Nat.mul_div_cancel' hdt] at hx
  exact hx.of_dvd (dvd_mul_left _ _)

theorem vanish117 {B L n t p : ℕ} (hp : p.Prime) (hpL : ¬p∣L) (hL : 0<L)
    (hs : supported114 B n) (hpb : p∣B) (k : ℕ) (ht : p^k∣t) :
    ∃ r : ℕ, supported114 B r ∧ r ≡ n [MOD L] ∧ r ≡ t [MOD p^k] := by
  refine ⟨n*p^(L.totient*k),extend117 hs hp.pos hpb _,?_,?_⟩
  · rw [pow_mul]
    simpa only [one_pow,mul_one] using
      (((Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hpL)).pow k).mul_left n)
  have he := Nat.le_mul_of_pos_left k (Nat.totient_pos.mpr hL)
  exact (dvd_mul_of_dvd_right (pow_dvd_pow p he) n).modEq_zero_nat.trans ht.modEq_zero_nat.symm

end Stage117
