import Skolem118

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

/-- Finite input from Kummer theory. Two prescribed differences need
to be nonzero modulo L. The congruence restrictions use 2L. -/
def detectUnique119 (P : ℕ) :=
  ∀ L W : ℕ, 0<L → 0<W →
    ∀ a b c : ℕ → ℕ,
    (∃ q ∈ P.primeFactors, ¬a q ≡ b q [MOD L]) →
    (∃ r ∈ P.primeFactors, ¬a r ≡ c r [MOD L]) →
    ∃ p : ℕ, p.Prime ∧ ¬p∣P*W ∧ 2*L∣p-1 ∧
      ∀ x y z : ℕ, supported114 P x → supported114 P y → supported114 P z →
      (∀ r ∈ P.primeFactors, x.factorization r ≡ a r [MOD 2*L]) →
      (∀ r ∈ P.primeFactors, y.factorization r ≡ b r [MOD 2*L]) →
      (∀ r ∈ P.primeFactors, z.factorization r ≡ c r [MOD 2*L]) →
      ¬x ≡ y [MOD p] ∧ ¬x ≡ z [MOD p]

structure FamilyUnique119 (u v : ℕ) where
  S : primes118
  c : values118
  d : values118
  E : ℕ → exps118
  f : triple116 u v
  z : ℕ
  seed : seedProfile118 f S c d E z
  curve : ∀ p : ℕ, p.Prime → curveProfile118 u v p (valueProfile118 S c d E p)

def valUnique119 {u v : ℕ} (X : FamilyUnique119 u v) :=
  valueProfile118 X.S X.c X.d X.E

def sigUnique119 {u v : ℕ} (X : FamilyUnique119 u v) (L : ℕ) (i : Fin 3) (q : ℕ) :=
  (X.c i*X.d i).factorization q + if q ∈ X.S i then X.E L i q else 0

def sameUnique119 {u v : ℕ} (X Y : FamilyUnique119 u v) (i j : Fin 3) :=
  ∀ L : ℕ, 0<L → ∀ q ∈ (pool114 u v).primeFactors,
    sigUnique119 X L i q ≡ sigUnique119 Y L j q [MOD L]

theorem compatUnique119 {u v L N : ℕ} (X : FamilyUnique119 u v)
    (hl : 0<L) (hn : 0<N) (hd : L∣N) (i : Fin 3) (q : ℕ) :
    sigUnique119 X N i q ≡ sigUnique119 X L i q [MOD L] := by
  unfold sigUnique119
  split_ifs
  · exact ((X.seed.2.2.1 i q).2 L N hl hn hd).add_left _
  exact Nat.ModEq.rfl

theorem supportUnique119 {u v : ℕ} (X : FamilyUnique119 u v) (M : ℕ) (i : Fin 3) :
    supported114 (pool114 u v) (valUnique119 X M i) := by
  obtain ⟨hc,hcv,hd,_,hs⟩ := X.seed.1 i
  have hh := supportedProfile118 (M:=M) hd hs (X.E M.totient i)
  unfold valUnique119 valueProfile118
  rw [mul_assoc]
  refine ⟨Nat.mul_pos hc hh.1,?_⟩
  intro p hp h
  rcases hp.dvd_mul.mp h with h|h
  · exact (h.trans hcv).trans (show v∣pool114 u v by
      unfold pool114;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  exact (hh.2 p hp h).trans (baseDvd114 _ _ _)

end Stage119
