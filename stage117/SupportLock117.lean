import ModelFamily117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def pairLock117 (s g p : ℕ) :=
  ∃ k : ℕ, p ≡ 33554435^k [MOD 6533] ∧ p ≡ g^k [MOD s]

def coverLock117 (u v : ℕ) :=
  u ≡ 16777217 [MOD 6533] ∧ v ≡ 1 [MOD 6533] ∧
  (∀ p : ℕ, p.Prime → p∣v ∨ p∣u-v+(v-u) → ∃ k : ℕ, p ≡ 2^k [MOD 6533]) ∧
  ∀ l : ℕ, l.Prime → l∣2*u+v → ∃ s g : ℕ, s∣u ∧ v ≡ 1 [MOD s] ∧
    (∀ i : ℕ, g^i ≡ 1 [MOD s] → 3∣i) ∧
    ∀ p : ℕ, p.Prime → p∣v ∨ (p∣2*u+v ∧ p≠l) → pairLock117 s g p

theorem supportLock117 {s g n : ℕ} (hn : 0<n)
    (hp : ∀ p : ℕ, p.Prime → p∣n → pairLock117 s g p) : pairLock117 s g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=1
    · exact ⟨0,by rw [h,pow_zero],by rw [h,pow_zero]⟩
    obtain ⟨p,hp',k,he⟩ := Nat.exists_prime_and_dvd h
    have hk : 0<k := Nat.pos_of_mul_pos_left (show 0<p*k by omega)
    have hlt : k<n := by rw [he];exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp'.one_lt hk)
    have hd : k∣n := by rw [he];exact dvd_mul_left _ _
    obtain ⟨i,hi,hi'⟩ := hp p hp' ⟨k,he⟩
    obtain ⟨j,hj,hj'⟩ := ih k hlt hk (fun l hl he => hp l hl (he.trans hd))
    exact ⟨i+j,by rw [he,pow_add];exact hi.mul hj,by rw [he,pow_add];exact hi'.mul hj'⟩

theorem centerLock117 {n : ℕ} (hn : 0<n)
    (hp : ∀ p : ℕ, p.Prime → p∣n → ∃ k : ℕ, p ≡ 2^k [MOD 6533]) :
    ∃ k : ℕ, n ≡ 2^k [MOD 6533] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=1
    · exact ⟨0,by rw [h,pow_zero]⟩
    obtain ⟨p,hp',k,he⟩ := Nat.exists_prime_and_dvd h
    have hk : 0<k := Nat.pos_of_mul_pos_left (show 0<p*k by omega)
    have hlt : k<n := by rw [he];exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp'.one_lt hk)
    have hd : k∣n := by rw [he];exact dvd_mul_left _ _
    obtain ⟨i,hi⟩ := hp p hp' ⟨k,he⟩
    obtain ⟨j,hj⟩ := ih k hlt hk (fun l hl he => hp l hl (he.trans hd))
    exact ⟨i+j,by rw [he,pow_add];exact hi.mul hj⟩

end Stage117
