import Factor119
import Radical119
import AlternativeDescent119
import RecoverUnique119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def thin119 (T : Set ℕ) :=
  Summable (fun q : T => (q.val : ℝ)⁻¹)

def sparse119 (S : primes118) (E : ℕ → exps118) :=
  ∃ (i : Fin 3) (T : Set ℕ) (D : ℕ) (a b : ℕ → ℕ), thin119 T ∧ 0<D ∧
    ∀ q : ℕ, q.Prime → q∉T → ∀ s ∈ S i, D*E q i s + b s ≡ a s [MOD q]

def diagonal119 (S : primes118) (E : ℕ → exps118) :=
  ∀ i, ∀ s ∈ S i, ∃ a b : ℕ, ∀ n : ℕ, 0<n → E n i s + b ≡ a [MOD n]

def primeCurve119 (u v r : ℕ) (x : values118) :=
  x 0 + x 2 ≡ 2*x 1+2*u [MOD r] ∧
  x 0*x 2 ≡ x 1^2 + u*x 1 + u*v [MOD r]

/-- External number-theoretic input. Its proof in GLOBAL119.md uses
Chebotarev and a sieve for the factors of shifted primes. -/
def rigidity119 (u v : ℕ) :=
  ∀ (S : primes118) (a : values118) (E : ℕ → exps118),
    (∀ i, 0<a i) → (∀ i, ∀ s ∈ S i, Nat.Prime s) →
    (∀ i s, compatibleProfile118 (fun m => E m i s)) →
    (∃ W : ℕ, 0<W ∧ ∀ r : ℕ, r.Prime → ¬r∣W → primeCurve119 u v r (term118 S a (E (r-1)))) →
    sparse119 S E → diagonal119 S E

theorem product119 {u v M : ℕ} {a : values118} (h : curveProfile118 u v (4*M) a) :
    primeCurve119 u v M a := by
  refine ⟨h.1.of_dvd (dvd_mul_left _ _),?_⟩
  have he : 4*(a 0*a 2) ≡ 4*(a 1^2+u*a 1+u*v) [MOD 4*M] := by
    obtain ⟨hs,hp⟩ := h
    rw [←ZMod.natCast_eq_natCast_iff] at hs hp ⊢
    push_cast at hs hp ⊢
    linear_combination ((a 0:ZMod (4*M))+a 2+2*a 1+2*u)*hs - hp
  exact Nat.ModEq.mul_left_cancel' (by decide : 4≠0) he

theorem basic119 {S : primes118} {c d : values118} {E : ℕ → exps118} {r : ℕ}
    (hr : r.Prime) (hu : ∀ i, ∀ s ∈ S i, Nat.Coprime s r) (i : Fin 3) :
    valueProfile118 S c d E r i ≡ term118 S (fun j => c j*d j) (E (r-1)) i [MOD r] := by
  unfold valueProfile118 term118 evalProfile118
  rw [Nat.totient_prime hr]
  apply Nat.ModEq.mul_left
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_prod,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro s hs
  rw [ZMod.natCast_eq_natCast_iff]
  apply euler119 hr (hu i s hs)
  simpa only [add_zero] using ((dvd_mul_left (r-1) r).modEq_zero_nat.add_left (E (r-1) i s))

theorem exterior119 {u v z : ℕ} {f : triple116 u v}
    {S : primes118} {c d : values118} {E : ℕ → exps118}
    (h : seedProfile118 f S c d E z)
    (he : ∀ p k : ℕ, p.Prime → curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k)))
    (r : ℕ) (hr : r.Prime) (ho : ¬r∣pool114 u v) :
    primeCurve119 u v r (term118 S (fun j => c j*d j) (E (r-1))) := by
  have hf i s hs := (h.1 i).2.2.2.2 s hs
  have hu : ∀ i, ∀ s ∈ S i, Nat.Coprime s r := by
    intro i s hs
    apply (Nat.coprime_primes (hf i s hs).1 hr).mpr
    rintro rfl
    exact ho ((hf i s hs).2.1.trans (baseDvd114 _ _ _))
  have hh (i : Fin 3) :=
    (reduceProfile118 hr.pos (Nat.mul_pos (by decide : 0<4) hr.pos) (dvd_mul_left r 4)
      h.2.2.1 i (fun s hs => (hf i s hs).1)).trans (basic119 (c:=c) (d:=d) hr hu i)
  obtain ⟨hl,hm⟩ := product119 (localCurveProfile118 h he _ (Nat.mul_pos (by decide : 0<4) hr.pos))
  exact ⟨((hh 0).add (hh 2)).symm.trans (hl.trans (((hh 1).mul_left 2).add_right _)),
    ((hh 0).mul (hh 2)).symm.trans (hm.trans ((((hh 1).pow 2).add ((hh 1).mul_left u)).add_right _))⟩

end Stage119
