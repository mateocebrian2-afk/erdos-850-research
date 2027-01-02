import Shift118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def disjoint118 (S : primes118) :=
  (∀ i, (S i).Nonempty ∧ ∀ p ∈ S i, Nat.Prime p) ∧
  ∀ i j p, p∈S i → p∈S j → i=j

def proper118 (u : ℕ) (T : values118) :=
  eq118 u 0 T ∧ T 0 ≠ 2*T 1 ∧ T 2 ≠ 2*T 1

/-- This is the precise finiteness input needed from the S-unit theorem. -/
def finiteTerms118 (u : ℕ) (S : primes118) (a : values118) :=
  Set.Finite {T : values118 | (∃ e, T=term118 S a e) ∧ proper118 u T}

theorem bigTerm118 {S : primes118} {a : values118} {L : ℕ}
    (hs : disjoint118 S) (ha : ∀ i, 0<a i) (hl : 0<L) (r y : exps118) (k : ℕ)
    (i : Fin 3) : k < term118 S a (shift118 r y L k) i := by
  obtain ⟨p,hp⟩ := (hs.1 i).1
  let e := shift118 r y L k
  have hd : p^(e i p) ∣ term118 S a e i :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q^(e i q)) hp) _
  have ht : 0<term118 S a e i := Nat.mul_pos (ha i)
    (Finset.prod_pos (fun q hq => pow_pos ((hs.1 i).2 q hq).pos _))
  have hk : k ≤ e i p := by
    exact (Nat.le_add_right k (y i p)).trans
      ((Nat.le_mul_of_pos_left _ hl).trans (Nat.le_add_left _ _))
  exact (Nat.lt_two_pow_self (n:=k)).trans_le
    ((Nat.pow_le_pow_left ((hs.1 i).2 p hp).two_le k).trans
    ((Nat.pow_le_pow_right ((hs.1 i).2 p hp).pos hk).trans (Nat.le_of_dvd ht hd)))

theorem noExact118 {u : ℕ} {S : primes118} {a : values118}
    (hs : disjoint118 S) (ha : ∀ i, 0<a i) (hf : finiteTerms118 u S a) :
    ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ L : ℕ, 0<L → ∀ r y : exps118,
      ¬eq118 u 0 (term118 S a (shift118 r y L k)) := by
  obtain ⟨B,hB⟩ := (hf.image (fun T => T 0)).bddAbove
  refine ⟨max B (2*u),?_⟩
  intro k hk L hl r y he
  let T := term118 S a (shift118 r y L k)
  have h0 : k<T 0 := bigTerm118 hs ha hl r y k 0
  have h2 : k<T 2 := bigTerm118 hs ha hl r y k 2
  have ht : T 0+T 2 = 2*T 1+2*u := by
    change T 0+T 2 ≡ 2*T 1+2*u [MOD 0] at he
    simpa [Nat.ModEq] using he
  have hp : proper118 u T := ⟨he,by omega,by omega⟩
  have hb : T 0≤B := hB ⟨T,⟨⟨_,rfl⟩,hp⟩,rfl⟩
  omega

end Stage118
