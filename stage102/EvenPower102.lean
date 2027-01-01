import EvenSquare102

/-! Any two independent odd-power centers force three primes in each
endpoint of an even match. The odd exponents may be different. -/
namespace Stage102
open Stage98
set_option maxHeartbeats 1500000

theorem dyadicDivisor102 {A B : ℕ} (ha : 8<A) (hb : 0<B)
    (ha2 : 2∣A) (hd : A∣B) (hc : B.primeFactors.card=2)
    (hn : ¬ contained98 B A) : ∃ m : ℕ, 3≤m ∧ A=2^m := by
  have ht : ∀ {p : ℕ}, p.Prime → p∣A → p=2 := by
    intro p hp hpa
    by_contra hp2
    have hu : B.primeFactors = {2,p} := by
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        simp only [Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl
        · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ha2.trans hd,hb.ne'⟩
        exact Nat.mem_primeFactors.mpr ⟨hp,hpa.trans hd,hb.ne'⟩
      rw [hc,Finset.card_pair (Ne.symm hp2)]
    apply hn
    intro r hr hrb
    have hh := Nat.mem_primeFactors.mpr ⟨hr,hrb,hb.ne'⟩
    rw [hu] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact ha2
    exact hpa
  have hh := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : A≠0) ht
  refine ⟨_,?_,hh⟩
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0<2) h.le
  omega

theorem rootOddForm102 {x Z k : ℕ} (hx : 0<x) (he : 2∣x)
    (hc : x.primeFactors.card=2 ∨ (x+2).primeFactors.card=2)
    (hk : 1<k) (ok : Odd k) (h : x+1=Z^k) (hZ : 9<Z) :
    ∃ m : ℕ, 3≤m ∧ (Z=2^m-1 ∨ Z=2^m+1) := by
  have ho : ¬ 2∣Z := by
    intro hd
    have := dvd_pow hd (by omega : k≠0)
    omega
  rcases hc with h0|h2
  · have hh : x=Z^k-1 := by omega
    have hd := Nat.pow_sub_one_dvd_pow_sub_one Z (one_dvd k)
    rw [pow_one,←hh] at hd
    have hn : ¬ contained98 x (Z-1) := by
      rw [hh]
      intro hs
      have ht := squareIndex98 (by omega : 1<Z) (by decide : 0<1) hk
        (by rwa [pow_one] : contained98 (Z^k-1) (Z^1-1))
      have := Nat.odd_iff.mp ok
      omega
    obtain ⟨m,hm,hm'⟩ := dyadicDivisor102 (by omega) hx (by omega) hd h0 hn
    exact ⟨m,hm,Or.inr (by omega)⟩
  have hh : x+2=Z^k+1 := by omega
  have hd : Z+1 ∣ x+2 := by rw [hh]; simpa using ok.nat_add_dvd_pow_add_pow Z 1
  have hn : ¬ contained98 (x+2) (Z+1) := by
    rw [hh]
    intro hs
    have ht := plusBound98 (by omega : 1<Z) hk
      (fun p hp hz => (hs p hp hz).trans (sqDv98 (by omega)))
    have := Nat.odd_iff.mp ok
    omega
  obtain ⟨m,hm,hm'⟩ := dyadicDivisor102 (by omega) (by omega) (by omega) hd h2 hn
  exact ⟨m,hm,Or.inl (by omega)⟩

theorem rootOddLarge102 {Z p q k : ℕ} (hZ : 0<Z) (h2 : ¬2∣Z)
    (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hpZ : p∣Z^k) (hqZ : q∣Z^k) : 9<Z := by
  have hp' := hp.dvd_of_dvd_pow hpZ
  have hq' := hq.dvd_of_dvd_pow hqZ
  have h3 : 3≤p := by
    have := hp.two_le
    have ht : p≠2 := by rintro rfl; contradiction
    omega
  have h4 : 3≤q := by
    have := hq.two_le
    have ht : q≠2 := by rintro rfl; contradiction
    omega
  have hc := hp.coprime_iff_not_dvd.mpr (fun h => hne
    ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hl := Nat.le_of_dvd hZ (hc.mul_dvd_of_dvd_of_dvd hp' hq')
  rcases lt_or_gt_of_ne hne with h|h
  · have := Nat.mul_le_mul h3 (show 4≤q by omega)
    omega
  have := Nat.mul_le_mul (show 4≤p by omega) h4
  omega

theorem evenOddPowers102 {x y Z W k l : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (he : Even x)
    (hc : x.primeFactors.card=2 ∨ (x+2).primeFactors.card=2)
    (hk : 1<k) (ok : Odd k) (hl : 1<l) (ol : Odd l)
    (hZ : x+1=Z^k) (hW : y+1=W^l) : False := by
  have hx2 := even_iff_two_dvd.mp he
  have hy2 := (hs 0 (by decide) 2 Nat.prime_two).mp hx2
  have hz2 : ¬2∣Z := by
    intro h
    have := dvd_pow h (by omega : k≠0)
    omega
  have hw2 : ¬2∣W := by
    intro h
    have := dvd_pow h (by omega : l≠0)
    omega
  obtain ⟨p,q,hp,hq,hne,hpx,hqx⟩ := twoPrimes98 hx hxy hs (by decide : 1≤2)
  have hpy := (hs 1 (by decide) p hp).mp hpx
  have hqy := (hs 1 (by decide) q hq).mp hqx
  rw [hZ] at hpx hqx
  rw [hW] at hpy hqy
  have hz := rootOddLarge102 (by omega) hz2 hp hq hne hpx hqx
  have hw := rootOddLarge102 (by omega) hw2 hp hq hne hpy hqy
  have hc' : y.primeFactors.card=2 ∨ (y+2).primeFactors.card=2 := by
    rwa [←supportEq102 (w:=x) (z:=y) hx (by omega) (hs 0 (by decide)),
      ←supportEq102 (by omega) (by omega) (hs 2 (by decide))]
  obtain ⟨m,hm,hm'⟩ := rootOddForm102 hx hx2 hc hk ok hZ hz
  obtain ⟨n,hn,hn'⟩ := rootOddForm102 (by omega) hy2 hc' hl ol hW hw
  have hzw : Z≠W := by
    intro h
    apply rankTwo98 hx hxy hs (by decide : 1≤2) (by omega : 0<l) (by omega : 0<k)
    rw [hZ,hW,h,←pow_mul,←pow_mul,mul_comm k l]
  have hs' : same98 Z W := by
    intro r hr
    have hh := hs 1 (by decide) r hr
    rw [hZ,hW] at hh
    exact ⟨fun h => hr.dvd_of_dvd_pow (hh.mp (dvd_pow h (by omega))),
           fun h => hr.dvd_of_dvd_pow (hh.mpr (dvd_pow h (by omega)))⟩
  rcases lt_or_gt_of_ne hzw with h|h
  · exact centerForms102 hm hn hz h hz2 hm' hn' (fun r hr => (hs' r hr).mpr)
  exact centerForms102 hn hm hw h hw2 hn' hm' (fun r hr => (hs' r hr).mp)

theorem evenPower102 {x y Z W k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (he : Even x)
    (hc : x.primeFactors.card=2 ∨ (x+2).primeFactors.card=2)
    (hk : k.Prime) (ok : Odd k) (hZ : x+1=Z^k) (hW : y+1=W^k) : False := by
  exact evenOddPowers102 hx hxy hs he hc hk.one_lt ok hk.one_lt ok hZ hW

end Stage102
