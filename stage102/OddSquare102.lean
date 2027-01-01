import Shape102
import Residue96

/-! Quadratic reciprocity rules out complete exchange of the two signs
at even square roots. The two-prime case then descends to a smaller match. -/
namespace Stage102
open Stage96 Stage98 Stage99
open scoped NumberTheorySymbols
set_option maxHeartbeats 1600000

theorem slot102 {n a : ℕ} {t : ℤ} (hn : Odd n)
    (h : ∀ p : ℕ, p.Prime → p∣n → (a:ℤ) ≡ t [ZMOD (p:ℤ)]) :
    J(a | n) = J(t | n) := by
  have hn' : ∀ p ∈ n.primeFactorsList, p ≠ 0 :=
    fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero
  rw [←Nat.prod_primeFactorsList hn.pos.ne',jacobiSym.list_prod_right hn',
    jacobiSym.list_prod_right hn']
  congr 1
  apply List.map_congr_left
  intro p hp
  exact jacobiSym.mod_left' (h p (Nat.prime_of_mem_primeFactorsList hp)
    (Nat.dvd_of_mem_primeFactorsList hp))

private theorem minus102 {z w : ℕ} (ho : w%2=1)
    (h : ∀ p : ℕ, p.Prime → p∣w → p∣z+2) :
    J(z | w)=J(-2 | w) := by
  apply slot102 (Nat.odd_iff.mpr ho)
  intro p hp hd
  apply Int.ModEq.add_right_cancel' 2
  rw [neg_add_cancel]
  apply Int.modEq_zero_iff_dvd.mpr
  exact_mod_cast h p hp hd

private theorem plus102 {z w : ℕ} (ho : w%2=1)
    (h : ∀ p : ℕ, p.Prime → p∣w+2 → p∣z) :
    J(↑(z+2:ℕ) | w+2)=J(2 | w+2) := by
  apply slot102 (Nat.odd_iff.mpr (by omega))
  intro p hp hd
  have hh := (Nat.modEq_zero_iff_dvd.mpr (h p hp hd)).add_right 2
  rw [zero_add] at hh
  exact_mod_cast Int.natCast_modEq_iff.mpr hh

private def character2 (u : ℕ) : ℤ := if u%8=1 ∨ u%8=7 then 1 else -1
private def character3 (u : ℕ) : ℤ := if u%8=1 ∨ u%8=3 then 1 else -1

private theorem chr2 {u : ℕ} (h : u%2=1) : J(2 | u) = character2 u := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr h),ZMod.χ₈_nat_eq_if_mod_eight,
      if_neg (by omega : u%2≠0)]
  rfl
private theorem chr3 {u : ℕ} (h : u%2=1) : J(-2 | u) = character3 u := by
  rw [jacobiSym.at_neg_two (Nat.odd_iff.mpr h),ZMod.χ₈'_nat_eq_if_mod_eight,
      if_neg (by omega : u%2≠0)]
  rfl

theorem noSwap102 {z w : ℕ} (hz : z%2=1) (hw : w%2=1) (h4 : z%4=w%4)
    (h : same98 z (w+2)) (k : same98 (z+2) w) : False := by
  have ha := minus102 (z:=z) hw (fun p hp => (k p hp).mpr)
  have hb := minus102 (z:=w) hz (fun p hp => (h p hp).mp)
  have hc := plus102 (z:=z) hw (fun p hp => (h p hp).mpr)
  have hd := plus102 (z:=w) hz (fun p hp => (k p hp).mp)
  have hz' : (z+2)%2=1 := by omega
  have hw' : (w+2)%2=1 := by omega
  rw [←jacobiSym.quadratic_reciprocity_if hz hw,hb,chr3 hw,chr3 hz] at ha
  rw [←jacobiSym.quadratic_reciprocity_if hz' hw',hd,chr2 hw',chr2 hz'] at hc
  have flip (a : ℕ) (hao : a%2=1) : character2 (a+2) = -character3 a := by
    unfold character2 character3
    split_ifs <;> omega
  rw [flip z hz,flip w hw] at hc
  have hn : character3 z ≠ 0 := by unfold character3; split <;> decide
  split at ha <;> split at hc <;> omega

private theorem split102 {z : ℕ} (hz : 1<z) (ho : z%2=1)
    (hc : (z*(z+2)).primeFactors.card=2) :
    ∃ p q : ℕ, p≠q ∧ z.primeFactors={p} ∧ (z+2).primeFactors={q} ∧
        (z*(z+2)).primeFactors={p,q} := by
  have he : Nat.Coprime z (z+2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho))
  rw [he.primeFactors_mul,Finset.card_union_of_disjoint he.disjoint_primeFactors] at hc
  have hpos (w : ℕ) (hw : 1<w) : 0<w.primeFactors.card := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hw.ne'
    exact Finset.card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  have h1 := hpos z hz
  have h2 := hpos (z+2) (by omega)
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show z.primeFactors.card=1 by omega)
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show (z+2).primeFactors.card=1 by omega)
  have hdis := he.disjoint_primeFactors
  rw [hp,hq] at hdis
  exact ⟨p,q,by simpa [ne_comm] using hdis,hp,hq,by rw [he.primeFactors_mul,hp,hq]; ext t; simp [or_comm]⟩

private theorem eqToSame102 {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (h : a.primeFactors=b.primeFactors) : same98 a b := by
  intro p hp
  have hm : p∈a.primeFactors ↔ p∈b.primeFactors := by rw [h]
  simpa [Nat.mem_primeFactors,hp,ha.ne',hb.ne'] using hm


theorem rootMatch102 {z w : ℕ} (hz : 1<z) (hzw : z<w) (ho : z%2=1) (hw : w%2=1)
    (h4 : z%4=w%4) (hc : (z*(z+2)).primeFactors.card=2)
    (he : (z*(z+2)).primeFactors=(w*(w+2)).primeFactors)
    (hs : same98 (z+1) (w+1)) : False := by
  obtain ⟨p,q,hpq,hp,hq,hL⟩ := split102 hz ho hc
  obtain ⟨r,s,hrs,hr,hst,hR⟩ := split102 (by omega : 1<w) hw (by rwa [←he])
  rw [hL,hR] at he
  have hpr : p=r ∨ p=s := by
    have hh : p∈({r,s}:Finset ℕ) := by rw [←he]; simp
    simpa using hh
  have hqr : q=r ∨ q=s := by
    have hh : q∈({r,s}:Finset ℕ) := by rw [←he]; simp
    simpa using hh
  rcases hpr with h|h
  · have h' : q=s := by omega
    have h0 := eqToSame102 (by omega : 0<z) (by omega : 0<w) (by rw [hp,hr,h])
    have h2 := eqToSame102 (by omega : 0<z+2) (by omega : 0<w+2) (by rw [hq,hst,h'])
    have hm (i : ℕ) (hi : i≤2) : same98 (z+i) (w+i) := by
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · exact h0
      · exact hs
      exact h2
    obtain ⟨a,b,ha,hb,hab,hd,hf⟩ := twoPrimes98 (by omega : 0<z) hzw hm (i:=0) (by decide)
    have hpa := Nat.mem_primeFactors.mpr (show a.Prime ∧ a∣z ∧ z≠0 from ⟨ha,hd,by omega⟩)
    have hpb := Nat.mem_primeFactors.mpr (show b.Prime ∧ b∣z ∧ z≠0 from ⟨hb,hf,by omega⟩)
    rw [hp,Finset.mem_singleton] at hpa hpb
    omega
  have h' : q=r := by omega
  exact noSwap102 ho hw h4 (eqToSame102 (by omega) (by omega) (by rw [hp,hst,h]))
    (eqToSame102 (by omega) (by omega) (by rw [hq,hr,h']))


private theorem sqRes102 {z : ℕ} (h : z%2=1) :
    (z%4=1 ∧ z*(z+2)%8=3) ∨ (z%4=3 ∧ z*(z+2)%8=7) := by
  rw [Nat.mul_mod]
  rcases (show z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 by omega) with hz|hz|hz|hz <;>
    rw [hz] <;> omega

theorem oddSquare102 {x y Z W : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ho : Odd x)
    (hc : x.primeFactors.card=2) (hZ : x+1=Z^2) (hW : y+1=W^2) : False := by
  have hx2 := Nat.odd_iff.mp ho
  have hy2 := hs 0 (by decide) 2 Nat.prime_two
  have hZ1 : 1<Z := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hZW : Z<W := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (by omega)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show Z≠0 by omega)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show W≠0 by omega)
  have he : x=z*(z+2) := by nlinarith
  have hf : y=w*(w+2) := by nlinarith
  have hz : z%2=1 := by
    by_contra h
    have hh := dvd_mul_of_dvd_left (show 2∣z by omega) (z+2)
    omega
  have hw : w%2=1 := by
    by_contra h
    have hh := dvd_mul_of_dvd_left (show 2∣w by omega) (w+2)
    omega
  have hz1 : 1<z := by
    by_contra! h
    rw [he,show z=1 by omega] at hc
    change (Nat.primeFactors 3).card = 2 at hc
    rw [Nat.prime_three.primeFactors,Finset.card_singleton] at hc
    omega
  have h8 := residues96 hs
  have h4 : z%4=w%4 := by
    have := sqRes102 hz
    have := sqRes102 hw
    omega
  have hc' := supportEq102 hx (by omega) (hs 0 (by decide))
  rw [he] at hc
  apply rootMatch102 hz1 (by omega : z<w) hz hw h4 hc
  · rw [←he,←hf]
    exact hc'
  intro p hp
  have hm := hs 1 (by decide) p hp
  rw [hZ,hW] at hm
  exact ⟨fun h => hp.dvd_of_dvd_pow (hm.mp (dvd_pow h (by decide))),
    fun h => hp.dvd_of_dvd_pow (hm.mpr (dvd_pow h (by decide)))⟩

end Stage102
