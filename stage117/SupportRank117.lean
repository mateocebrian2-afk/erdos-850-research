import Main116

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2300000

def baseRank117 (u v : ℕ) := (u-v+(v-u))*(2*u+v)

def labelRank117 (z u v : ℕ) (i : Fin 3) : ℕ :=
  (target114 z u v i.val).gcd (pool114 u v)

def primesRank117 (z u v : ℕ) : Finset ℕ :=
  Finset.univ.biUnion (fun i : Fin 3 => (labelRank117 z u v i).primeFactors)

/-- Disjointness allows one column for each active prime, with only one
nonzero block, regardless of the total number of allowed primes. -/
theorem supportRank117 {z u v : ℕ} (hP : 0<pool114 u v)
    (hl : layer114 u v (pool114 u v) z) :
    primesRank117 z u v ⊆ (baseRank117 u v).primeFactors ∧
    ∀ p : ℕ, p.Prime → ∀ i : Fin 3, p∣labelRank117 z u v i →
      p ∈ primesRank117 z u v ∧
        ∀ j : Fin 3, p∣labelRank117 z u v j ↔ j=i := by
  have hd : baseRank117 u v∣pool114 u v := by
    unfold baseRank117 pool114
    rw [mul_assoc (u*v)]
    exact dvd_mul_left _ _
  constructor
  · intro p h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hi
    have hh := (hl.2.1 i.val (by omega)).1.1.2 p hp hp'
    have hb : base114 u v i.val∣baseRank117 u v := by
      unfold base114 baseRank117
      split_ifs
      · exact dvd_mul_right _ _
      exact dvd_mul_left _ _
    exact Nat.mem_primeFactors.mpr ⟨hp,hh.trans hb,(Nat.pos_of_dvd_of_pos hd hP).ne'⟩
  intro p hp i hi
  refine ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Nat.mem_primeFactors.mpr
    ⟨hp,hi,(Nat.gcd_pos_of_pos_right _ hP).ne'⟩⟩,?_⟩
  intro j
  refine ⟨?_,fun h => h.symm ▸ hi⟩
  intro hj
  by_contra hn
  have hh : (labelRank117 z u v i).Coprime (labelRank117 z u v j) :=
    hl.2.2 i.val j.val (by omega) (by omega) (by omega)
  have he := Nat.dvd_gcd hi hj
  rw [hh.gcd_eq_one] at he
  exact hp.not_dvd_one he

/-- A fixed internal residue fixes precisely the sets of active primes for
each row. All larger auxiliary tests retain this information. -/
theorem stableRank117 {z w u v M : ℕ} (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M)
    (hz : w ≡ z [MOD v*pool114 u v]) (hl : layer114 u v M w) (i : Fin 3) :
    ∃ n : ℕ, supported114 (labelRank117 z u v i) n ∧
      n ≡ target114 w u v i.val [MOD M] ∧
      ∀ p : ℕ, p.Prime → (p∣n ↔ p∣labelRank117 z u v i) := by
  obtain ⟨n,hs,hn⟩ := (exactScreen114 hM
    (fun _ _ hp => hp.trans ((baseDvd114 _ _ i.val).trans hd))).mp (hl.2.1 i.val (by omega)).1
  have he : n.gcd (pool114 u v)=labelRank117 z u v i :=
    ((hn.of_dvd hd).trans (project114 hv hz).2).gcd_eq
  have h (p : ℕ) (hp : p.Prime) (hpn : p∣n) : p∣labelRank117 z u v i := by
    rw [←he]
    exact Nat.dvd_gcd hpn ((hs.2 p hp hpn).trans (baseDvd114 _ _ _))
  refine ⟨n,⟨hs.1,h⟩,hn,fun p hp => ⟨h p hp,?_⟩⟩
  rw [←he]
  exact fun hp' => hp'.trans (Nat.gcd_dvd_left _ _)

end Stage117

