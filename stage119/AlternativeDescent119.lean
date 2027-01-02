import MainDescent119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

def localDescent119 (u v : ℕ) (S : primes118) (a : values118) (E : ℕ → exps118) (L : ℕ) :=
  ∀ M : ℕ, 0<M → ∃ y : exps118, curveProfile118 u v M (term118 S a y) ∧
    ∀ i, ∀ q ∈ S i, y i q ≡ E L i q [MOD L]

theorem localBothDescent119 {u v z L : ℕ} {f : triple116 u v}
    {S : primes118} {c d : values118} {E : ℕ → exps118}
    (h : seedProfile118 f S c d E z)
    (he : ∀ p k : ℕ, p.Prime → curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k)))
    (hL : 0<L) : localDescent119 u v S (fun i => c i*d i) E L := by
  intro M hm
  let N := L*L*M
  have hn : 0<N := Nat.mul_pos (Nat.mul_pos hL hL) hm
  have hd : L∣N.totient := by
    have hh := Nat.totient_gcd_mul_totient_mul L L
    rw [Nat.gcd_self, mul_assoc L.totient L.totient L] at hh
    have h1 := Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hL) hh
    apply dvd_trans _ (Nat.totient_dvd_of_dvd (show L*L∣N from dvd_mul_right _ _))
    exact ⟨L.totient,h1.trans (mul_comm _ _)⟩
  let y : exps118 := fun i p => E N.totient i p + N*N.totient
  have hc := localCurveProfile118 h he N hn
  have hM : M∣N := dvd_mul_left _ _
  refine ⟨y,⟨hc.1.of_dvd hM,hc.2.of_dvd hM⟩,?_⟩
  intro i p _
  have hh := (h.2.2.1 i p).2 _ _ hL (Nat.totient_pos.mpr hn) hd
  exact ((dvd_mul_of_dvd_right hd N).modEq_zero_nat.add_left (E N.totient i p)).trans
    (by rw [add_zero];exact hh)

theorem alternativeDescent119 {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hf : anchors116 u v f) (hs : survives118 f) :
    match113 u v ∨ ∃ S a E, family118 u v S a ∧
      ∀ L : ℕ, 0<L → strideDescent119 u v a∣L →
        localDescent119 u v S a E L ∧
        ∀ e, followsDescent119 S E L e → exactDescent119 u S a e → ¬conicDescent119 u v S a e := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨S,c,d,E,z,h,he,_,ha,hl,_⟩ := (survivor118 hu hv hc hne hf).mp hs
  refine ⟨S,_,E,ha,fun L hL hd => ⟨localBothDescent119 h he hL,?_⟩⟩
  intro e hr h1 h2
  exact hn (mainDescent119 hu hv hc hne h ha.1 hl hL hd hr h1 h2)

end Stage119
