import Pass115

/-! Any modulus transmitted from the step to all three rows must divide
twice the numerator of the step. The modulus can use new primes. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem second115 {u v x m : ℕ} (h : ∀ i : ℕ, i≤2 → poly112 x u v i ≡ v [MOD m]) :
    m∣2*u := by
  have he : poly112 x u v 0+poly112 x u v 2=poly112 x u v 1+poly112 x u v 1+2*u := by
    norm_num [poly112]
    ring
  have hh := (h 0 (by decide)).add (h 2 (by decide))
  rw [he] at hh
  have h1 := (h 1 (by decide)).add (h 1 (by decide))
  exact Nat.modEq_zero_iff_dvd.mp (h1.add_left_cancel (by simpa only [add_zero] using hh))

theorem common115 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {m : ℕ} (h : ∀ i : ℕ, i≤2 → num112 x y i ≡ den112 x y i [MOD m]) :
    m∣2*u := by
  apply second115 (x:=x) (v:=v)
  intro i hi
  obtain ⟨_,_,_,_,_,hd,_,hz,_⟩ := row112 hx hxy hs hu hv hc he hi
  have hh := (h i hi).mul_left (v/den112 x y i)
  rwa [hz,Nat.div_mul_cancel hd] at hh

def transfer115 (B s m : ℕ) :=
  ∀ n : ℕ, supported114 B n → n ≡ 1 [MOD s] → n ≡ 1 [MOD m]

theorem sign115 {B s t r : ℕ} (hs : ¬r ≡ 1 [MOD s]) (hr : r*r ≡ 1 [MOD s])
    (h : ∀ p : ℕ, p.Prime → p∣B →
      (p ≡ 1 [MOD 3] ∧ p^t ≡ 1 [MOD s]) ∨ (p ≡ 2 [MOD 3] ∧ p^t ≡ r [MOD s])) :
    transfer115 B s 3 := by
  have aux (n : ℕ) (hn : supported114 B n) :
      (n ≡ 1 [MOD 3] ∧ n^t ≡ 1 [MOD s]) ∨ (n ≡ 2 [MOD 3] ∧ n^t ≡ r [MOD s]) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h1 : n=1
      · subst n
        exact Or.inl ⟨Nat.ModEq.rfl,by rw [one_pow]⟩
      obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd h1
      have hk0 := Nat.pos_of_mul_pos_left (show 0<p*k by rw [←hk];exact hn.1)
      have hlt : k<n := by rw [hk];exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hk0)
      have hd : k∣n := by rw [hk];exact dvd_mul_left _ _
      have hh := ih k hlt ⟨hk0,fun r hr h' => hn.2 r hr (h'.trans hd)⟩
      have hf := h p hp (hn.2 _ hp ⟨k,hk⟩)
      rw [hk,mul_pow]
      rcases hf with ⟨hp0,hp1⟩|⟨hp0,hp1⟩ <;> rcases hh with ⟨hk1,hk2⟩|⟨hk1,hk2⟩
      · exact Or.inl ⟨(hp0.mul hk1).trans (by decide),(hp1.mul hk2).trans (by rw [one_mul])⟩
      · exact Or.inr ⟨(hp0.mul hk1).trans (by decide),(hp1.mul hk2).trans (by rw [one_mul])⟩
      · exact Or.inr ⟨(hp0.mul hk1).trans (by decide),(hp1.mul hk2).trans (by rw [mul_one])⟩
      exact Or.inl ⟨(hp0.mul hk1).trans (by decide),(hp1.mul hk2).trans hr⟩
  intro n hn he
  rcases aux n hn with h1|h1
  · exact h1.1
  exact (hs (h1.2.symm.trans (by simpa only [one_pow] using he.pow t))).elim

end Stage115
