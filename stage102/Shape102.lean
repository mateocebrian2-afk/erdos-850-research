import Count101

/-! The exact distribution of primes in a rank-six match with minimal support. -/
namespace Stage102
open Stage98 Stage99
set_option maxHeartbeats 1500000

theorem supportEq102 {w z : ℕ} (hw : 0<w) (hz : 0<z) (hs : same98 w z) :
    w.primeFactors = z.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
  exact ⟨fun h => ⟨h.1,(hs p h.1).mp h.2.1,hz.ne'⟩,fun h => ⟨h.1,(hs p h.1).mpr h.2.1,hw.ne'⟩⟩

theorem twoBases102 {w z : ℕ} (hw : 0<w) (hz : 0<z) (hs : same98 w z)
    (hc : w.primeFactors.card=2) :
    ∃ p q a b c d : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      w=p^a*q^b ∧ z=p^c*q^d := by
  obtain ⟨p,q,hpq,hw'⟩ := Finset.card_eq_two.mp hc
  have hz' := (supportEq102 hw hz hs).symm.trans hw'
  obtain ⟨hp,hpw,_⟩ := Nat.mem_primeFactors.mp (show p∈w.primeFactors by rw [hw']; simp)
  obtain ⟨hq,hqw,_⟩ := Nat.mem_primeFactors.mp (show q∈w.primeFactors by rw [hw']; simp)
  have aux {a : ℕ} (ha : 0<a) (he : a.primeFactors={p,q}) :
      a=p^a.factorization p*q^a.factorization q := by
    have h : (∏ r ∈ a.primeFactors, r ^ a.factorization r) = a :=
      Nat.factorization_prod_pow_eq_self ha.ne'
    rw [he,Finset.prod_pair hpq] at h
    exact h.symm
  exact ⟨p,q,_,_,_,_,hp,hq,hpq,
    hp.factorization_pos_of_dvd hw.ne' hpw,hq.factorization_pos_of_dvd hw.ne' hqw,
    hp.factorization_pos_of_dvd hz.ne' ((hs p hp).mp hpw),
    hq.factorization_pos_of_dvd hz.ne' ((hs q hq).mp hqw),aux hw hw',aux hz hz'⟩

theorem oddSupport102 {w z : ℕ} (hw : 0<w) (hz : 0<z)
    (hs : same98 w z) : same98 (oddPart99 w) (oddPart99 z) := by
  intro p hp
  by_cases h : p=2
  · subst p
    exact iff_of_false (oddIsOdd99 hw) (oddIsOdd99 hz)
  have eq (n : ℕ) : p∣oddPart99 n ↔ p∣n := by
    refine ⟨fun hd => hd.trans (oddDvd99 n),fun hd => ?_⟩
    rw [←oddFactor99 n] at hd
    exact (hp.dvd_mul.mp hd).resolve_left (fun ht =>
      h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow ht)))
  rw [eq,eq,hs p hp]

theorem singleOdd102 {w z : ℕ} (hw : 0<w) (hz : 0<z)
    (hs : same98 w z) (hc : (oddPart99 w).primeFactors.card=1) :
    proportional99 w z := by
  obtain ⟨p,hw'⟩ := Finset.card_eq_one.mp hc
  have h := supportEq102 (oddPos99 hw) (oddPos99 hz) (oddSupport102 hw hz hs)
  have aux {a : ℕ} (ha : 0<a) (he : a.primeFactors={p}) :
      ∃ r : ℕ, 0<r ∧ a=p^r := by
    have hh : (∏ q ∈ a.primeFactors, q ^ a.factorization q) = a :=
      Nat.factorization_prod_pow_eq_self ha.ne'
    rw [he,Finset.prod_singleton] at hh
    obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp (show p∈a.primeFactors by rw [he]; simp)
    exact ⟨_,hp.factorization_pos_of_dvd ha.ne' hpd,hh.symm⟩
  obtain ⟨r,hr,er⟩ := aux (oddPos99 hw) hw'
  obtain ⟨s,hs',es⟩ := aux (oddPos99 hz) (h.symm.trans hw')
  exact ⟨s,r,hs',hr,by rw [er,es,←pow_mul,←pow_mul,mul_comm r]⟩

theorem evenCard102 {w : ℕ} (hw : 0<w) (he : 2∣w) :
    w.primeFactors.card = (oddPart99 w).primeFactors.card + 1 := by
  have hh : w.primeFactors = insert 2 (oddPart99 w).primeFactors := by
    have ht := Nat.prime_two.factorization_pos_of_dvd hw.ne' he
    conv_lhs => rw [←oddFactor99 w]
    rw [Nat.primeFactors_mul (by positivity) (oddPos99 hw).ne',
      Nat.primeFactors_prime_pow ht.ne' Nat.prime_two,Finset.singleton_union]
  rw [hh,Finset.card_insert_of_notMem]
  exact fun h => oddIsOdd99 hw (Nat.mem_primeFactors.mp h).2.1

theorem shape102 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : ¬ relation99 x y)
    (h6 : (x*(x+1)*(x+2)).primeFactors.card=6) :
    (x+1).primeFactors.card=2 ∧
    (Odd x → x.primeFactors.card=2 ∧ (x+2).primeFactors.card=2) ∧
    (Even x →
      ((oddPart99 x).primeFactors.card=1 ∧ (oddPart99 (x+2)).primeFactors.card=2 ∧
        ¬proportional99 (x+2) (y+2)) ∨
      ((oddPart99 x).primeFactors.card=2 ∧ (oddPart99 (x+2)).primeFactors.card=1 ∧
        ¬proportional99 x y)) := by
  have two (i : ℕ) (h : i≤2) : 2≤(x+i).primeFactors.card := by
    obtain ⟨p,q,hp,hq,hne,hp',hq'⟩ := twoPrimes98 hx hxy hs h
    exact Finset.one_lt_card.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp',by omega⟩,
      q,Nat.mem_primeFactors.mpr ⟨hq,hq',by omega⟩,hne⟩
  have h0 : 2≤x.primeFactors.card := two 0 (by decide)
  have h1 := two 1 (by decide)
  have h2 := two 2 (by decide)
  have next (n : ℕ) : Nat.Coprime n (n+1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hc : Nat.Coprime (x*(x+2)) (x+1) := (next x).mul_left (next (x+1)).symm
  rw [mul_right_comm,hc.primeFactors_mul,Finset.card_union_of_disjoint hc.disjoint_primeFactors] at h6
  rcases Nat.even_or_odd x with he|ho
  · have hx2 := even_iff_two_dvd.mp he
    have hx2' := (Nat.dvd_add_right hx2).mpr (dvd_refl 2)
    have hcap : x.primeFactors ∩ (x+2).primeFactors = {2} := by
      ext p
      rw [Finset.mem_inter,Finset.mem_singleton,Nat.mem_primeFactors,Nat.mem_primeFactors]
      refine ⟨fun h => (Nat.prime_dvd_prime_iff_eq h.1.1 Nat.prime_two).mp
        ((Nat.dvd_add_right h.1.2.1).mp h.2.2.1),?_⟩
      rintro rfl
      exact ⟨⟨Nat.prime_two,hx2,hx.ne'⟩,⟨Nat.prime_two,hx2',by omega⟩⟩
    rw [Nat.primeFactors_mul hx.ne' (by omega)] at h6
    have hc' := Finset.card_union_add_card_inter x.primeFactors (x+2).primeFactors
    rw [hcap,Finset.card_singleton] at hc'
    have h0' := evenCard102 hx hx2
    have h2' := evenCard102 (by omega) hx2'
    have hne : ¬ Odd x := by rw [Nat.odd_iff]; omega
    by_cases h : (oddPart99 x).primeFactors.card=1
    · have hp := singleOdd102 hx (by omega : 0<y) (hs 0 (by decide)) h
      have hnp : ¬ proportional99 (x+2) (y+2) :=
        fun e => hi ((rankIff99 hx hxy hs).mpr ⟨hp,e⟩)
      have hh : (oddPart99 (x+2)).primeFactors.card≠1 :=
        fun e => hnp (singleOdd102 (by omega) (by omega) (hs 2 (by decide)) e)
      exact ⟨by omega,fun he' => (hne he').elim,fun _ => Or.inl ⟨h,by omega,hnp⟩⟩
    have hh : (oddPart99 (x+2)).primeFactors.card=1 := by omega
    have hp := singleOdd102 (by omega : 0<x+2) (by omega : 0<y+2) (hs 2 (by decide)) hh
    have hnp : ¬ proportional99 x y :=
      fun e => hi ((rankIff99 hx hxy hs).mpr ⟨e,hp⟩)
    exact ⟨by omega,fun he' => (hne he').elim,fun _ => Or.inr ⟨by omega,hh,hnp⟩⟩
  have hop : x.Coprime (x+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ho)
  rw [hop.primeFactors_mul,Finset.card_union_of_disjoint hop.disjoint_primeFactors] at h6
  exact ⟨by omega,fun _ => ⟨by omega,by omega⟩,
    fun h => by rw [Nat.odd_iff] at ho; rw [Nat.even_iff] at h; omega⟩

end Stage102
