import ExcludeMix114

/-! A noncyclic source. The same two primes allow separate exponent
assignments at 3 and 5, but no joint assignment at both primes. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113

set_option maxHeartbeats 800000

private theorem smallMix114 (r i : ℕ) :
    ∃ k : Fin 5, r^i ≡ (r%15)^k.val [MOD 15] := by
  have he : r ≡ r%15 [MOD 15] := by simp [Nat.ModEq]
  have h5 : ∀ a : Fin 15, a.val^5 ≡ a.val [MOD 15] := by decide
  induction i with
  | zero => exact ⟨0,by simp [Nat.ModEq]⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    have hh := hk.mul he
    rw [←pow_succ,←pow_succ] at hh
    by_cases h : k.val=4
    · rw [h] at hh
      refine ⟨1,?_⟩
      change r^(i+1) ≡ (r%15)^1 [MOD 15]
      rw [pow_one]
      exact hh.trans (h5 ⟨r%15,by omega⟩)
    exact ⟨⟨k.val+1,by omega⟩,hh⟩

theorem noncyclicMix114 (r : ℕ) :
    ¬ (∃ i : ℕ, 7 ≡ r^i [MOD 15]) ∨ ¬ (∃ j : ℕ, 11 ≡ r^j [MOD 15]) := by
  have hf : ∀ a : Fin 15,
      (∀ i : Fin 5, ¬ 7 ≡ a.val^i.val [MOD 15]) ∨
      (∀ i : Fin 5, ¬ 11 ≡ a.val^i.val [MOD 15]) := by decide
  rcases hf ⟨r%15,by omega⟩ with hl|hr
  · left
    rintro ⟨i,hi⟩
    obtain ⟨k,hk⟩ := smallMix114 r i
    exact hl k (hi.trans hk)
  right
  rintro ⟨i,hi⟩
  obtain ⟨k,hk⟩ := smallMix114 r i
  exact hr k (hi.trans hk)

theorem progressionMix114 {p j u : ℕ} (hp : p.Prime) (hj : p=931+960*j)
    (hu : u=135237525+139450080*j) (hm : Squarefree (33809381+34862520*j)) :
    ¬ match113 u 1 ∧ 2*u+1=7^4*11^2*p ∧ 15∣u ∧
      u ≡ 21 [MOD 32] ∧ p ≡ 1 [MOD 15] ∧ p ≡ 3 [MOD 4] := by
  have hE : 2*u+1=7^4*11^2*p := by norm_num;omega
  have hu15 : 15∣u := by omega
  refine ⟨?_,hE,hu15,by unfold Nat.ModEq;omega,by unfold Nat.ModEq;omega,by unfold Nat.ModEq;omega⟩
  apply excludeMix114 (u:=u) (v:=1) (r:=p) (m:=33809381+34862520*j)
    (by omega) (by decide) (Nat.coprime_one_right _) (by omega) hu15 (by omega) hm
  intro l hl hh
  rw [one_mul,hE] at hh
  rcases hl.dvd_mul.mp hh with h|h
  · right
    rcases hl.dvd_mul.mp h with h|h
    · have h7 := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 7)).mp (hl.dvd_of_dvd_pow h)
      subst l
      decide
    have h11 := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 11)).mp (hl.dvd_of_dvd_pow h)
    subst l
    decide
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl hp).mp h)

theorem separateMix114 :
    7*11^2 ≡ 1 [MOD 3] ∧ 7*11^2 ≡ 3 [MOD 4] ∧
    7^4*11 ≡ 1 [MOD 5] ∧ 7^4*11 ≡ 3 [MOD 4] ∧
    ∀ i j : ℕ, 7^i*11^j ≡ 1 [MOD 15] → ¬ 7^i*11^j ≡ 3 [MOD 4] := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro i j h15 h4
  have hn : 0<7^i*11^j := by positivity
  obtain ⟨l,hl,hh,hbad⟩ := transferMix114 hn (by decide : 0<1) h15
    (fun h => (show ¬ 3 ≡ 1 [MOD 4] by decide) (h4.symm.trans h))
  rw [mul_one] at hh
  rcases hl.dvd_mul.mp hh with h|h
  · have h7 := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 7)).mp (hl.dvd_of_dvd_pow h)
    subst l
    exact hbad (by decide)
  have h11 := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 11)).mp (hl.dvd_of_dvd_pow h)
  subst l
  exact hbad (by decide)

end Stage114
