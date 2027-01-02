import ImageProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

theorem supportedProfile118 {B d M : ℕ} {S : Finset ℕ}
    (hd : supported114 B d) (hs : ∀ p ∈ S, Nat.Prime p ∧ p∣B ∧ ¬p∣d) (e : ℕ → ℕ) :
    supported114 B (d*evalProfile118 S M e) := by
  unfold evalProfile118
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,mul_one] using hd
  | @insert p s hps ih =>
    obtain ⟨hp,hpb,_⟩ := hs p (Finset.mem_insert_self _ _)
    have ht := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hps,mul_left_comm,mul_comm (p^_)]
    exact extend117 ht hp.pos hpb _

theorem divisibleProfile118 {M p e : ℕ} {S : Finset ℕ}
    (hm : 0<M) (hp : p.Prime) (hs : p ∈ S) (hd : p^e∣M) (t : ℕ → ℕ) :
    p^e∣evalProfile118 S M t := by
  have he : e ≤ M := ((Nat.lt_two_pow_self (n:=e)).le.trans
    (Nat.pow_le_pow_left hp.two_le e)).trans (Nat.le_of_dvd hm hd)
  have hlo := (Nat.le_mul_of_pos_right M (Nat.totient_pos.mpr hm)).trans
    (Nat.le_add_left (M*M.totient) (t p))
  exact (pow_dvd_pow p (he.trans hlo)).trans
    (Finset.dvd_prod_of_mem (fun q => q^(t q + M*M.totient)) hs)

theorem reduceProfile118 {M N : ℕ} {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {E : ℕ → Fin 3 → ℕ → ℕ} (hm : 0<M) (hn : 0<N) (hmn : M∣N)
    (he : ∀ i : Fin 3, ∀ p : ℕ, compatibleProfile118 (fun L => E L i p))
    (i : Fin 3) (hs : ∀ p ∈ S i, Nat.Prime p) :
    valueProfile118 S c d E N i ≡ valueProfile118 S c d E M i [MOD M] := by
  have hp (p : ℕ) (h : p∈S i) :
      p^(E N.totient i p + N*N.totient) ≡ p^(E M.totient i p + M*M.totient) [MOD M] := by
    have ht := Nat.totient_pos.mpr hm
    have ht' := Nat.totient_pos.mpr hn
    have htdiv := Nat.totient_dvd_of_dvd hmn
    have hne := Nat.le_of_dvd hn hmn
    apply powerProfile118 (hs p h) hm
    · exact (hne.trans (Nat.le_mul_of_pos_right N ht')).trans (Nat.le_add_left _ _)
    · exact (Nat.le_mul_of_pos_right M ht).trans (Nat.le_add_left _ _)
    apply ((he i p).2 _ _ ht ht' htdiv).add
    exact (dvd_mul_of_dvd_right htdiv N).modEq_zero_nat.trans (dvd_mul_left _ _).modEq_zero_nat.symm
  have aux (s : Finset ℕ) (h : s⊆S i) :
      evalProfile118 s N (E N.totient i) ≡ evalProfile118 s M (E M.totient i) [MOD M] := by
    unfold evalProfile118
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty];exact Nat.ModEq.rfl
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps,Finset.prod_insert hps]
      exact (hp p (h (Finset.mem_insert_self _ _))).mul (ih fun q hq => h (Finset.mem_insert_of_mem hq))
  exact (aux _ (Finset.Subset.refl _)).mul_left (c i*d i)

end Stage118
