import Avoid118
import Main118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

abbrev signedExps118 := Fin 3 → ℕ → ℤ

def signedTerm118 (S : primes118) (a : values118) (e : signedExps118) (i : Fin 3) : ℚ :=
  (a i : ℚ) * ∏ q ∈ S i, (q : ℚ)^(e i q)

def signedSet118 (u : ℕ) (S : primes118) (a : values118) (r : ℕ) : Set ℤ :=
  {t | ∃ e : signedExps118, e 1 r = t ∧
    signedTerm118 S a e 0 + signedTerm118 S a e 2 = 2*signedTerm118 S a e 1 + 2*(u : ℚ)}

def localOne118 (u : ℕ) (S : primes118) (a : values118) (r L b : ℕ) :=
  ∀ M : ℕ, 0<M → ∃ y : exps118, eq118 u M (term118 S a y) ∧ ∃ k : ℕ, y 1 r = b + L*k

def signedOne118 (u : ℕ) (S : primes118) (a : values118) (r L b : ℕ) :=
  ∃ t ∈ signedSet118 u S a r, (b : ℤ) ≡ t [ZMOD (L : ℤ)]

/-- Restrict just one central exponent. All other exponents on the
global side are allowed to be arbitrary signed integers. -/
theorem signedFailure118 {u p r : ℕ} {S : primes118} {a : values118} {E : ℕ → exps118}
    (hp : p.Prime) (hc : compatibleProfile118 (fun L => E L 1 r))
    (hi : irrational118 p (fun L => E L 1 r)) (hl : allShifts118 u S a E)
    (ht : (signedSet118 u S a r).Finite) :
    ∃ h : ℕ, ∀ L : ℕ, 0<L → p^h∣L →
      ∃ b : ℕ, b<L ∧ localOne118 u S a r L b ∧ ¬signedOne118 u S a r L b := by
  obtain ⟨h,hh⟩ := avoid118 hp hc hi ht
  refine ⟨h,fun L hL hd => ⟨E L 1 r,hc.1 L hL,?_,?_⟩⟩
  · intro M hm
    obtain ⟨y,hy⟩ := hl L hL 0 M hm
    exact ⟨_,hy,0+y 1 r,rfl⟩
  · rintro ⟨t,ht',he⟩
    exact hh L hL hd t ht' he

theorem signedSurvivor118 {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hf : anchors116 u v f) (hs : survives118 f) :
    ∃ (S : primes118) (a : values118), family118 u v S a ∧
      ∀ j : Fin 3, j.val≠1 → ∀ p ∈ S j, ∃ r ∈ S 1, (signedSet118 u S a r).Finite →
        ∃ h : ℕ, ∀ L : ℕ, 0<L → p^h∣L →
          ∃ b : ℕ, b<L ∧ localOne118 u S a r L b ∧ ¬signedOne118 u S a r L b := by
  obtain ⟨S,c,d,E,z,h,_,hi,ha,hl,_⟩ := (survivor118 hu hv hc hne hf).mp hs
  refine ⟨S,_,ha,fun j hj p hp => ?_⟩
  have he : (1 : Fin 3) ≠ j := by rintro rfl; exact hj rfl
  obtain ⟨r,hr,hir⟩ := hi 1 j hj he p hp
  exact ⟨r,hr,signedFailure118 ((ha.1.1 j).2 p hp) (h.2.2.1 1 r) hir hl⟩

end Stage118
