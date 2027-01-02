import Main116

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096


abbrev modulusFamily117 : ℕ := 97*6533

def inFamily117 (b p : ℕ) := ∃ k : ℕ, p ≡ b^k [MOD modulusFamily117]

theorem supportFamily117 {b n : ℕ} (hn : 0<n)
    (hp : ∀ p : ℕ, p.Prime → p∣n → inFamily117 b p) : inFamily117 b n := by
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

def coverFamily117 (u v : ℕ) :=
  u ≡ 16777217 [MOD modulusFamily117] ∧ v ≡ 1 [MOD modulusFamily117] ∧
  (∀ p : ℕ, p.Prime → p∣v ∨ p∣u-v+(v-u) → inFamily117 2 p) ∧
  ∀ l : ℕ, l.Prime → l∣2*u+v → ∃ b : ℕ, (b=5 ∨ b=6710887) ∧
    ∀ p : ℕ, p.Prime → p∣v ∨ (p∣2*u+v ∧ p≠l) → inFamily117 b p

theorem polyFamily117 {u v : ℕ} (hu : u ≡ 16777217 [MOD modulusFamily117])
    (hv : v ≡ 1 [MOD modulusFamily117]) (x i : ℕ) :
    poly112 x u v i ≡ poly112 x 16777217 1 i [MOD modulusFamily117] := by
  unfold poly112
  split_ifs <;> exact (hu.mul_right _).add hv

theorem reduceFamily117 {n b x i : ℕ} (hb : b=2 ∨ b=5 ∨ b=6710887)
    (hn : 0<n) (hs : ∀ p : ℕ, p.Prime → p∣n → inFamily117 b p)
    (he : n ≡ poly112 x 16777217 1 i [MOD modulusFamily117]) :
    ∃ k : ℕ, (b^6)^k ≡ poly112 x 16777217 1 i [MOD 6533] := by
  obtain ⟨j,hj⟩ := supportFamily117 hn hs
  have ht := hj.symm.trans he
  have h97 : b^j ≡ 1 [MOD 97] := by
    apply (ht.of_dvd (by decide : 97∣modulusFamily117)).trans
    have aux (w : ℕ) : 16777217*w+1 ≡ 1 [MOD 97] := by
      simpa only [zero_add] using
        (dvd_mul_of_dvd_left (show 97∣16777217 by decide) w).modEq_zero_nat.add_right 1
    unfold poly112
    split_ifs <;> exact aux _
  obtain ⟨k,hk⟩ := sixthPair116 hb h97
  rw [hk,pow_mul] at ht
  exact ⟨k,ht.of_dvd (by decide)⟩

end Stage117
