import RankBases99

/-! Six multiplicatively independent entries need at least six primes.
The two endpoints can share only 2. At one of them the odd parts alone
must support a nonzero valuation minor. -/
namespace Stage101
open Stage98 Stage99

private theorem sameOdd101 {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    (hs : same98 w z) : same98 (oddPart99 w) (oddPart99 z) := by
  intro p hp
  by_cases h : p = 2
  · subst p
    exact iff_of_false (oddIsOdd99 hw) (oddIsOdd99 hz)
  have he (n : ℕ) : p ∣ oddPart99 n ↔ p ∣ n := by
    refine ⟨fun hd => hd.trans (oddDvd99 n), fun hd => ?_⟩
    rw [← oddFactor99 n] at hd
    exact (hp.dvd_mul.mp hd).resolve_left (fun ht =>
      h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow ht)))
  rw [he, he, hs p hp]

private theorem endpointCount101 {w z t : ℕ} (hw : 0 < w) (hz : 0 < z)
    (ht : 0 < t) (hs : same98 w z) (hi : ¬ proportional99 w z)
    (ho : 1 < oddPart99 w) (hc : Nat.Coprime (oddPart99 w) t)
    (htwo : 2 ≤ t.primeFactors.card) : 4 ≤ (w*t).primeFactors.card := by
  obtain ⟨p,hp,hpw⟩ := Nat.exists_prime_and_dvd ho.ne'
  obtain ⟨q,hq,hqp,hqw,_⟩ := rankMinor98 (oddPos99 hw) (oddPos99 hz)
    (sameOdd101 hw hz hs) (fun a b ha hb he => hi ⟨a,b,ha,hb,he⟩) hp hpw
  have hn := (oddPos99 hw).ne'
  have hu : 1 < (oddPart99 w).primeFactors.card := Finset.one_lt_card.mpr
    ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqw,hn⟩,p,Nat.mem_primeFactors.mpr ⟨hp,hpw,hn⟩,hqp⟩
  apply le_trans _ (Finset.card_le_card (Nat.primeFactors_mono
    (mul_dvd_mul_right (oddDvd99 w) t) (by positivity : w*t ≠ 0)))
  rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors]
  omega

/-- An independent matching pair of triples requires six distinct primes
already in the product of the smaller triple. -/
theorem sixPrimes101 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : ¬ relation99 x y) :
    6 ≤ (x*(x+1)*(x+2)).primeFactors.card := by
  have two (i : ℕ) (h : i ≤ 2) : 2 ≤ (x+i).primeFactors.card := by
    obtain ⟨p,q,hp,hq,hne,hp',hq'⟩ := twoPrimes98 hx hxy hs h
    exact Finset.one_lt_card.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp',by omega⟩,
      q,Nat.mem_primeFactors.mpr ⟨hq,hq',by omega⟩,hne⟩
  have ends : 4 ≤ (x*(x+2)).primeFactors.card := by
    by_cases h : proportional99 x y
    · have h2 : ¬ proportional99 (x+2) (y+2) :=
        fun e => hi ((rankIff99 hx hxy hs).mpr ⟨h,e⟩)
      rw [mul_comm]
      apply endpointCount101 (by omega) (by omega) hx (hs 2 (by decide)) h2
        (oddLarge99 hx hxy hs (by decide)) _ (two 0 (by decide))
      apply Nat.coprime_of_dvd
      intro p hp hp2 hp0
      have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((Nat.dvd_add_right hp0).mp (hp2.trans (oddDvd99 (x+2))))
      subst p
      exact oddIsOdd99 (by omega) hp2
    apply endpointCount101 hx (hx.trans hxy) (by omega) (hs 0 (by decide)) h
      (oddLarge99 hx hxy hs (i:=0) (by decide)) _ (two 2 (by decide))
    apply Nat.coprime_of_dvd
    intro p hp hp0 hp2
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((Nat.dvd_add_right (hp0.trans (oddDvd99 x))).mp hp2)
    subst p
    exact oddIsOdd99 hx hp0
  have next (n : ℕ) : Nat.Coprime n (n+1) := by
    apply Nat.coprime_of_dvd
    intro p hp h0 h1
    exact hp.not_dvd_one ((Nat.dvd_add_right h0).mp h1)
  have hc : Nat.Coprime (x*(x+2)) (x+1) := (next x).mul_left (next (x+1)).symm
  rw [mul_right_comm, hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors]
  exact Nat.add_le_add ends (two 1 (by decide))

end Stage101
