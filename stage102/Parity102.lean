import Residue96
import FlipElim99
import SmallBase100

/-! A constraint on a two-base row following a large common divisor.
The determinant need not be coprime to the modulus. -/
namespace Stage102
open Stage99
set_option maxHeartbeats 1500000

private theorem stripExp102 {X M D : ℕ} (hX : 1<X) (hd : D≠0) (h : M∣X^D-1)
    (hc : Nat.Coprime D M.totient) : M∣X-1 := by
  have hh := ((Nat.modEq_iff_dvd' (Nat.pow_pos hX.le)).mpr h).symm
  have hc' : Nat.Coprime (X^D) M := Nat.coprime_iff_gcd_eq_one.mpr
    (by rw [hh.gcd_eq,Nat.gcd_one_left])
  have hu := Nat.ModEq.pow_totient (hc'.of_dvd_left (dvd_pow_self _ hd))
  have hf := (Nat.modEq_iff_dvd' (Nat.pow_pos hX.le)).mp hu.symm
  have hg := Nat.dvd_gcd h hf
  rwa [Nat.pow_sub_one_gcd_pow_sub_one,hc.gcd_eq_one,pow_one] at hg

private theorem mayLift102 {X M D : ℕ} (hX : 1<X) (hm : 0<M) (hd : 0<D)
    (ho : 2∣M → Odd D) (hc : ∀ l : ℕ, l.Prime → l∣M → Nat.Coprime D (l-1))
    (h : M∣X^D-1) : M∣(X-1)*D := by
  have hx : 0<X-1 := by omega
  have hx' := Nat.one_lt_pow hd.ne' hX
  apply (Nat.factorization_prime_le_iff_dvd hm.ne' (by positivity)).mp
  intro l hl
  by_cases hlm : l∣M
  · have hlx := stripExp102 hX hd.ne' (hlm.trans h) (by rw [Nat.totient_prime hl]; exact hc l hl hlm)
    have hld := (Nat.factorization_le_iff_dvd hm.ne' (by omega)).mpr h l
    rcases hl.eq_two_or_odd with rfl|hl2
    · have h2 := Nat.prime_two.factorization_pos_of_dvd hm.ne' hlm
      have ha : 2^(M.factorization 2) ∣ M :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl
      have ht : Nat.Coprime D (2^(M.factorization 2)).totient := by
        rw [Nat.totient_prime_pow Nat.prime_two h2]
        simpa using (Nat.coprime_two_right.mpr (ho hlm)).pow_right (M.factorization 2-1)
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
        (dvd_mul_of_dvd_left (stripExp102 hX hd.ne' (ha.trans h) ht) D)
    have hlX : ¬ l∣X := fun hh => hl.not_dvd_one ((Nat.dvd_sub_iff_right hX.le hh).mp hlx)
    letI : Fact l.Prime := ⟨hl⟩
    have hu := padicValNat.pow_sub_pow (Nat.odd_iff.mpr hl2) hX hlx hlX hd.ne'
    rw [one_pow,←Nat.factorization_def _ hl,←Nat.factorization_def _ hl,
      ←Nat.factorization_def _ hl] at hu
    rwa [Nat.factorization_mul hx.ne' hd.ne',Finsupp.add_apply,←hu]
  rw [Nat.factorization_eq_zero_of_not_dvd hlm]
  exact Nat.zero_le _

/-- The order conditions let us keep each prime power up to the loss
given by its exact multiplicity in D. -/
theorem liftPower102 {X M D : ℕ} (hX : 1<X) (hm : 0<M) (hd : 0<D)
    (ho : 2∣M → Odd D) (hc : ∀ l : ℕ, l.Prime → l∣M → Nat.Coprime D (l-1))
    (h : M∣X^D-1) : M/M.gcd D∣X-1 := by
  have hh := mayLift102 hX hm hd ho hc h
  have hg := Nat.gcd_pos_of_pos_left D hm
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact hh

private theorem elim102 {p q M a b c d : ℕ} (hp : 1<p) (ha : 0<a)
    (hf : p^a*q^b ≡ 1 [MOD M]) (hg : p^c*q^d ≡ 1 [MOD M]) :
    M∣p^(diffFlip99 (a*d) (c*b))-1 := by
  have hc : M.Coprime (p^a*q^b) :=
    (Nat.coprime_iff_gcd_eq_one.mpr (by rw [hf.gcd_eq,Nat.gcd_one_left])).symm
  have hcp := hc.of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _)
  have he : p^(a*d) ≡ p^(c*b) [MOD M] := by
    have hl := hf.pow d
    have hr := hg.pow b
    rw [mul_pow,←pow_mul,←pow_mul,one_pow,mul_comm b d] at hl
    rw [mul_pow,←pow_mul,←pow_mul,one_pow] at hr
    have hcd := hc.of_dvd_right (dvd_mul_left (q^b) (p^a))
    have hh := (hcd.pow_right d)
    rw [←pow_mul,mul_comm b d] at hh
    exact Nat.ModEq.cancel_right_of_coprime hh.gcd_eq_one (hl.trans hr.symm)
  have aux {i j : ℕ} (hij : i≤j) (h : p^i ≡ p^j [MOD M]) : M∣p^(j-i)-1 := by
    apply (Nat.modEq_iff_dvd' (show 1≤p^(j-i) from Nat.pow_pos hp.le)).mp
    apply Nat.ModEq.cancel_left_of_coprime (hcp.pow_right i).gcd_eq_one
    rwa [mul_one,←pow_add,Nat.add_sub_of_le hij]
  unfold diffFlip99
  rcases le_total (a*d) (c*b) with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact aux h he
  rw [Nat.sub_eq_zero_of_le h,add_zero]
  exact aux h he.symm

def reducedDivisor102 (M D : ℕ) := M/M.gcd D

theorem twoBase102 {p q M a b c d : ℕ} (hp : 1<p) (hq : 1<q)
    (ha : 0<a) (hb : 0<b) (hm : 0<M)
    (hf : p^a*q^b ≡ 1 [MOD M]) (hg : p^c*q^d ≡ 1 [MOD M])
    (hd : 0<diffFlip99 (a*d) (c*b))
    (ho : 2∣M → Odd (diffFlip99 (a*d) (c*b)))
    (hc : ∀ l : ℕ, l.Prime → l∣M → Nat.Coprime (diffFlip99 (a*d) (c*b)) (l-1)) :
    let H := reducedDivisor102 M (diffFlip99 (a*d) (c*b))
    H∣p-1 ∧ H∣q-1 ∧ (H+1)^(a+b) ≤ p^a*q^b := by
  have h1 := liftPower102 hp hm hd ho hc (elim102 hp ha hf hg)
  have h2 := elim102 hq hb (d:=c) (by rwa [mul_comm] : q^b*p^a ≡ 1 [MOD M])
    (by rwa [mul_comm] : q^d*p^c ≡ 1 [MOD M])
  rw [mul_comm b c,mul_comm d a,show diffFlip99 (c*b) (a*d)=diffFlip99 (a*d) (c*b) by unfold diffFlip99; omega] at h2
  have h3 := liftPower102 hq hm hd ho hc h2
  refine ⟨h1,h3,?_⟩
  have hl := Nat.le_of_dvd (show 0<p-1 by omega) h1
  have hr := Nat.le_of_dvd (show 0<q-1 by omega) h3
  dsimp only [reducedDivisor102]
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) a) (Nat.pow_le_pow_left (by omega) b)


open Stage96 Stage98
open scoped NumberTheorySymbols

private theorem residueTwo102 {p D : ℕ} (hD : Odd D) (hm : p∣2^D-1) :
    J(2 | p) = 1 := by
  have hh := Int.natCast_modEq_iff.mpr ((Nat.modEq_iff_dvd'
    (show 1≤(2:ℕ)^D by exact Nat.pow_pos (by decide))).mpr hm).symm
  push_cast at hh
  have hj := jacobiSym.mod_left' hh
  rw [jacobiSym.one_left,jacobiSym.pow_left] at hj
  rcases jacobiSym.trichotomy 2 p with h|h|h
  · rw [h,zero_pow hD.pos.ne'] at hj
    omega
  · exact h
  rw [h,hD.neg_one_pow] at hj
  omega

theorem dyadicResidue102 {x y C a b c d : ℕ} (hx : Odd x)
    (hs : same98 x y) (ha : 0<a)
    (he : x+1=2^a*C^b) (hf : y+1=2^c*C^d)
    (hD : Odd (diffFlip99 (a*d) (c*b))) :
    (x%8=1 ∨ x%8=7) ∧ (∀ p : ℕ, p.Prime → p∣x → p%8=1 ∨ p%8=7) := by
  have aux {p : ℕ} (hp : p.Prime) (hd : p∣x) : J(2 | p) = 1 := by
    apply residueTwo102 hD
    apply elim102 (q:=C) (by decide) ha
    · rw [←he]
      simpa only [zero_add] using hd.modEq_zero_nat.add_right 1
    rw [←hf]
    simpa only [zero_add] using ((hs p hp).mp hd).modEq_zero_nat.add_right 1
  have test {p : ℕ} (h : Odd p) (hj : J(2 | p)=1) : p%8=1 ∨ p%8=7 := by
    rw [jacobiSym.at_two h,ZMod.χ₈_nat_eq_if_mod_eight,if_neg (by have := Nat.odd_iff.mp h; omega)] at hj
    split at hj <;> omega
  refine ⟨test hx ?_,fun p hp hd => test (hp.odd_of_ne_two (by
    rintro rfl; have := Nat.odd_iff.mp hx; omega)) (aux hp hd)⟩
  have hn : ∀ p ∈ x.primeFactorsList, p ≠ 0 :=
    fun p hh => (Nat.prime_of_mem_primeFactorsList hh).ne_zero
  rw [←Nat.prod_primeFactorsList hx.pos.ne',jacobiSym.list_prod_right hn]
  apply List.prod_eq_one
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  exact aux (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)

theorem oddRight102 {p q i a b c d : ℕ} (hp : 1<p) (hq : 1<q)
    (ha : 0<a) (hb : 0<b)
    (hf : p^a*q^b ≡ 1 [MOD 2^i]) (hg : p^c*q^d ≡ 1 [MOD 2^i])
    (hd : Odd (diffFlip99 (a*d) (c*b))) :
    2^i∣p-1 ∧ 2^i∣q-1 ∧ (2^i+1)^(a+b) ≤ p^a*q^b := by
  have hc : ∀ l : ℕ, l.Prime → l∣2^i → Nat.Coprime (diffFlip99 (a*d) (c*b)) (l-1) := by
    intro l hl h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h)
    exact Nat.coprime_one_right _
  have hh := twoBase102 hp hq ha hb (by positivity) hf hg hd.pos (fun _ => hd) hc
  simpa only [reducedDivisor102,((Nat.coprime_two_right.mpr hd).symm.pow_left i).gcd_eq_one,
    Nat.div_one] using hh


private theorem oneSlot102 {w C a b : ℕ} (hw : w%8=1) (ha : 0<a)
    (he : w+1=2^a*C^b) : a=1 ∧ C^b%4=1 := by
  have ha1 : a=1 := by
    by_contra hn
    have hh : 4∣w+1 := by
      rw [he]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2≤a by omega)) _
    omega
  rw [ha1,pow_one] at he
  omega

private theorem unitMod102 {C r : ℕ} (hc : 1<C) (hr : Odd r) (h4 : C^r%4=1) :
    C%4=1 := by
  have h := stripExp102 (M:=4) hc hr.pos.ne' (by omega)
    (by rw [show Nat.totient 4=2 by decide]; exact Nat.coprime_two_right.mpr hr)
  omega

private theorem threeSlot102 {w C r : ℕ} (hc : 1<C) (hr : Odd r)
    (hw : 3∣w+2) (he : w+1=2^1*C^r) : C%3=1 := by
  rw [pow_one] at he
  have h := stripExp102 (M:=3) hc hr.pos.ne' (by omega)
    (by rw [Nat.totient_prime Nat.prime_three]; exact Nat.coprime_two_right.mpr hr)
  omega

private theorem sevenSlot102 {w C a b : ℕ} (hw : w%8=7) (hc : Odd C) (ha : 0<a)
    (he : w+1=2^a*C^b) : 3≤a := by
  have := Nat.odd_iff.mp (hc.pow (n:=b))
  by_contra hn
  rcases (show a=1 ∨ a=2 by omega) with rfl|rfl
  · rw [pow_one] at he
    omega
  rw [show (2:ℕ)^2=4 by decide] at he
  omega

/-- At odd starts with a two-base center of odd determinant, there
are only two possibilities once the right pair has odd determinant as well. -/
theorem paritySplit102 {x y C a b c d p q e f g h : ℕ} (hx : Odd x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hC : C.Prime) (oC : Odd C)
    (ha : 0<a) (hc : 0<c)
    (he : x+1=2^a*C^b) (hf : y+1=2^c*C^d)
    (hD : Odd (diffFlip99 (a*d) (c*b)))
    (hp : p.Prime) (hq : q.Prime) (hpe : 0<e) (hqf : 0<f)
    (hg : x+2=p^e*q^f) (hh : y+2=p^g*q^h)
    (hE : Odd (diffFlip99 (e*h) (g*f))) :
    (x%8=1 ∧ y%8=1 ∧ a=1 ∧ c=1 ∧ C%12=1 ∧ 3∣x+2 ∧ b<d ∧ x+1∣y+1) ∨
    (x%8=7 ∧ y%8=7 ∧ 3≤a ∧ 3≤c ∧ C=3 ∧ p%8=1 ∧ q%8=1) := by
  obtain ⟨hw,hp8⟩ := dyadicResidue102 hx (hs 0 (by decide)) ha he hf hD
  have hn : ¬3∣x := by
    intro ht
    have := hp8 _ Nat.prime_three ht
    omega
  have ht := residues96 hs
  rcases hw with hw|hw
  · left
    have hv : y%8=1 := by omega
    obtain ⟨rfl,hb4⟩ := oneSlot102 hw ha he
    obtain ⟨rfl,hd4⟩ := oneSlot102 hv hc hf
    have hp' : Odd b ∨ Odd d := by
      simp only [one_mul,diffFlip99,Nat.odd_iff] at hD ⊢
      omega
    have hC4 : C%4=1 := hp'.elim (fun h => unitMod102 hC.one_lt h hb4)
      (fun h => unitMod102 hC.one_lt h hd4)
    have h3 : 3∣x+2 := by
      have hh : ¬3∣x+1 := by
        rw [he]
        intro hh
        obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hC).mp
          (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hh).resolve_left (by decide)))
        omega
      rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with ht|ht|ht <;> omega
    have hC3 : C%3=1 := hp'.elim (fun h => threeSlot102 hC.one_lt h h3 he)
      (fun h => threeSlot102 hC.one_lt h ((hs 2 (by decide) 3 Nat.prime_three).mp h3) hf)
    have hbd : b<d := by
      by_contra! h
      have := Nat.mul_le_mul_left (2^1) (Nat.pow_le_pow_right hC.pos h)
      omega
    refine ⟨hw,hv,rfl,rfl,by omega,h3,hbd,?_⟩
    rw [he,hf]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hbd.le)
  right
  have hv : y%8=7 := by omega
  have hx' : p^e*q^f ≡ 1 [MOD 2^3] := by
    rw [←hg]
    change (x+2)%8=1%8
    omega
  have hy' : p^g*q^h ≡ 1 [MOD 2^3] := by
    rw [←hh]
    change (y+2)%8=1%8
    omega
  obtain ⟨hp',hq',_⟩ := oddRight102 hp.one_lt hq.one_lt hpe hqf hx' hy' hE
  have := hp.one_lt
  have := hq.one_lt
  have h3 : 3∣x+1 := by
    have hh : ¬3∣x+2 := by
      rw [hg]
      intro hh
      rcases Nat.prime_three.dvd_mul.mp hh with h|h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h)
        omega
      obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with ht|ht|ht <;> omega
  rw [he] at h3
  have hC3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hC).mp
    (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h3).resolve_left
      (fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h))))
  exact ⟨hw,hv,sevenSlot102 hw oC ha he,sevenSlot102 hv oC hc hf,hC3.symm,by omega,by omega⟩

end Stage102
