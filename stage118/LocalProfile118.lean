import ScreenProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

theorem localProfile118 {a b M : ℕ} (h : ∀ p k : ℕ, p.Prime → p^k∣M →
    a ≡ b [MOD p^k]) : a ≡ b [MOD M] := by
  rw [Nat.modEq_iff_dvd,←Int.dvd_natAbs,Int.natCast_dvd_natCast]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  have hh := h p k hp hd
  rwa [Nat.modEq_iff_dvd,←Int.dvd_natAbs,Int.natCast_dvd_natCast] at hh

theorem curveTransferProfile118 {u v M : ℕ} {a b : Fin 3 → ℕ}
    (h : ∀ i : Fin 3, a i ≡ b i [MOD M]) (he : curveProfile118 u v M b) :
    curveProfile118 u v M a := by
  constructor
  · exact ((h 0).add (h 2)).trans (he.1.trans (((h 1).mul_left 2).add_right _).symm)
  exact ((((h 0).pow 2).add ((h 2).pow 2)).add_right _).trans (he.2.trans
    ((((h 0).mul_left 2).mul (h 2)).add (((h 1).add_right u).mul_left (4*u))).symm)

theorem localCurveProfile118 {u v z : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {E : ℕ → Fin 3 → ℕ → ℕ}
    (h : seedProfile118 f S c d E z)
    (he : ∀ p k : ℕ, p.Prime → curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k)))
    (M : ℕ) (hm : 0<M) : curveProfile118 u v M (valueProfile118 S c d E M) := by
  have hh (p k : ℕ) (hp : p.Prime) (hd : p^k∣M) :
      curveProfile118 u v (p^k) (valueProfile118 S c d E M) := by
    refine curveTransferProfile118 ?_ (he p k hp)
    intro i
    exact reduceProfile118 (pow_pos hp.pos k) hm hd h.2.2.1 i
      (fun q hq => ((h.1 i).2.2.2.2 q hq).1)
  exact ⟨localProfile118 (fun p k hp hd => (hh p k hp hd).1),
    localProfile118 (fun p k hp hd => (hh p k hp hd).2)⟩

end Stage118
