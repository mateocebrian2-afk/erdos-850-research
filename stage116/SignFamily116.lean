import OmitFamily116

/-! Quadratic signs can be chosen separately for every omitted prime. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2400000

def agreeFamily116 (s n : ℕ) :=
  (n ≡ 1 [MOD 3] ∧ n^(s/2) ≡ 1 [MOD s]) ∨
  (n ≡ 2 [MOD 3] ∧ n^(s/2) ≡ s-1 [MOD s])

theorem congrFamily116 {s n a : ℕ} (h3 : n ≡ a [MOD 3]) (hs : n ≡ a [MOD s])
    (ha : agreeFamily116 s a) : agreeFamily116 s n := by
  rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact Or.inl ⟨h3.trans hl,(hs.pow _).trans hr⟩
  exact Or.inr ⟨h3.trans hl,(hs.pow _).trans hr⟩

theorem signsFamily116 {s n : ℕ} (hs : 2<s) (hn : 0<n)
    (hp : ∀ p : ℕ, p.Prime → p∣n → agreeFamily116 s p) : agreeFamily116 s n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=1
    · subst n
      exact Or.inl ⟨Nat.ModEq.rfl,by rw [one_pow]⟩
    obtain ⟨p,hp',k,he⟩ := Nat.exists_prime_and_dvd h
    have hk : 0<k := Nat.pos_of_mul_pos_left (show 0<p*k by omega)
    have hlt : k<n := by rw [he];exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp'.one_lt hk)
    have hd : k∣n := by rw [he];exact dvd_mul_left _ _
    have h1 := hp p hp' ⟨k,he⟩
    have h2 := ih k hlt hk (fun l hl he => hp l hl (he.trans hd))
    have hr : (s-1)*(s-1) ≡ 1 [MOD s] := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 2≤s by omega)
      rw [hm,show 2+m-1=m+1 by omega,show (m+1)*(m+1)=(2+m)*m+1 by ring]
      exact Nat.ModEq.self_mul_add
    unfold agreeFamily116
    rw [he,mul_pow]
    rcases h1 with ⟨hp0,hp1⟩|⟨hp0,hp1⟩ <;> rcases h2 with ⟨hk0,hk1⟩|⟨hk0,hk1⟩
    · exact Or.inl ⟨(hp0.mul hk0).trans (by decide),(hp1.mul hk1).trans (by rw [one_mul])⟩
    · exact Or.inr ⟨(hp0.mul hk0).trans (by decide),(hp1.mul hk1).trans (by rw [one_mul])⟩
    · exact Or.inr ⟨(hp0.mul hk0).trans (by decide),(hp1.mul hk1).trans (by rw [mul_one])⟩
    exact Or.inl ⟨(hp0.mul hk0).trans (by decide),(hp1.mul hk1).trans hr⟩

theorem signFamily116 {s u v : ℕ} {Q : ℕ → Prop} (hv : 0<v) (hs : 2<s) (hd : s∣u)
    (hp : ∀ p : ℕ, p.Prime → p∣v ∨ Q p → agreeFamily116 s p) :
    transmitFamily116 u v 3 Q := by
  have hh : ¬ 1 ≡ s-1 [MOD s] := by
    intro he
    have := he.eq_of_lt_of_lt (by omega) (by omega)
    omega
  intro n hn h he
  have he' := (he.of_dvd hd).pow (s/2)
  have h1 := signsFamily116 hs hn (fun p h' h'' => hp p h' (h p h' h''))
  have h2 := signsFamily116 hs hv (fun p h' h'' => hp p h' (Or.inl h''))
  rcases h1 with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases h2 with ⟨hc,he⟩|⟨hc,he⟩
  · exact ha.trans hc.symm
  · exact (hh (hb.symm.trans (he'.trans he))).elim
  · exact (hh (he.symm.trans (he'.symm.trans hb))).elim
  exact ha.trans hc.symm

end Stage116
