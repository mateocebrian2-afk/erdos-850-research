import DigitProbe113

/-!
Combine two independent local targets for the same exponent. Each
correction is neutral at the other prime and at the auxiliary primes
3, 5 and 7. Reserving a factor of 23 allows a later choice modulo 47.
-/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

private theorem boostProbe113 {m a : ℕ} (h : a ≡ 1 [MOD m]) (n : ℕ) :
    a^(m^n) ≡ 1 [MOD m^n] := by
  suffices H : a^(m^n) ≡ 1 [MOD m^(n+1)] from H.of_dvd (pow_dvd_pow _ (by omega))
  induction n with
  | zero => simpa
  | succ n ih =>
    have H := Nat.modEq_iff_dvd.mp ih.symm
    have H' := Nat.modEq_iff_dvd.mp
      (ih.of_dvd (dvd_pow_self m (Nat.succ_ne_zero n))).symm
    have hh := mul_dvd_mul (dvd_geom_sum₂_self H') H
    rw [geom_sum₂_mul] at hh
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd,pow_succ m n, pow_mul]
    rw [pow_succ m (n+1),mul_comm]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_one,one_pow] using hh

theorem neutralProbe113 {m a t n : ℕ} (h : a ≡ 1 [MOD m]) (ht : m^n∣t) :
    a^t ≡ 1 [MOD m^n] := by
  obtain ⟨k,rfl⟩ := ht
  rw [pow_mul]
  simpa only [one_pow] using (boostProbe113 h n).pow k

theorem pairProbe113 {a p q b l c w d v r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : 0<a)
    (hb : 0<b) (hb2 : p=2 → 2≤b) (hpa : ¬p∣a)
    (hd : p^b ∣ a-1) (he : ¬p^(b+1) ∣ a-1) (hS : ¬p∣q*105*23)
    (hc : ¬p∣c) (ht : c+w ≡ d [MOD p^b])
    (hl : 0<l) (hl2 : q=2 → 2≤l) (hqa : ¬q∣a)
    (hd' : q^l ∣ a-1) (he' : ¬q^(l+1) ∣ a-1) (hS' : ¬q∣p*105*23)
    (hc' : ¬q∣c) (ht' : c+v ≡ r [MOD q^l])
    (h105 : a ≡ 1 [MOD 105]) (n B : ℕ) (hn : 0<n) :
    ∃ t : ℕ, B≤t ∧ 23∣t ∧ a^t ≡ 1 [MOD 105^n] ∧
      c*a^t+w ≡ d [MOD p^n] ∧ c*a^t+v ≡ r [MOD q^n] := by
  let S := (q*105*23)^n
  let T := (p*105*23)^n
  obtain ⟨i,hi,h1⟩ := digitProbe113 hp ha hb hb2 hpa hd he
    (by exact fun h => hS (hp.dvd_of_dvd_pow h) : ¬p∣S) hc ht n B
  obtain ⟨j,_,h2⟩ := digitProbe113 hq ha hl hl2 hqa hd' he'
    (by exact fun h => hS' (hq.dvd_of_dvd_pow h) : ¬q∣T) hc' ht' n B
  have hp0 : a ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' ha).mpr ((dvd_pow_self p hb.ne').trans hd)).symm
  have hq0 : a ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' ha).mpr ((dvd_pow_self q hl.ne').trans hd')).symm
  have hs : 0<S := by unfold S;have := hq.pos;positivity
  refine ⟨S*i+T*j,hi.trans ((Nat.le_mul_of_pos_left i hs).trans (Nat.le_add_right _ _)),
    dvd_add (dvd_mul_of_dvd_left (dvd_pow (dvd_mul_left _ _) hn.ne') _)
      (dvd_mul_of_dvd_left (dvd_pow (dvd_mul_left _ _) hn.ne') _),?_,?_,?_⟩
  · apply neutralProbe113 h105
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  · have H := neutralProbe113 hp0 (show p^n∣T*j from dvd_mul_of_dvd_left
      (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
    rw [pow_add]
    simpa only [mul_one] using (((H.mul_left (a^(S*i))).mul_left c).add_right w).trans
      (by rw [mul_one];exact h1)
  · have H := neutralProbe113 hq0 (show q^n∣S*i from dvd_mul_of_dvd_left
      (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
    rw [pow_add]
    exact (((H.mul_right (a^(T*j))).mul_left c).add_right v).trans (by rw [one_mul];exact h2)
end Stage113
