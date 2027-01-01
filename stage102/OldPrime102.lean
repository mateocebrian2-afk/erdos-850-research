import Shape102

/-! Distinct one-prime supports before taking odd powers force a residue
condition modulo the prime exponent on the opposite side. -/
namespace Stage102
open Stage98
set_option maxHeartbeats 1500000

private theorem stripMinus102 {Z p k : ℕ} (hZ : 1<Z) (hp : p.Prime) (hk : k.Prime)
    (hc : ¬k∣p-1) (h : p∣Z^k-1) : p∣Z-1 := by
  have hh := ((Nat.modEq_iff_dvd' (Nat.pow_pos hZ.le)).mpr h).symm
  have hc' : Nat.Coprime (Z^k) p := Nat.coprime_iff_gcd_eq_one.mpr
    (by rw [hh.gcd_eq,Nat.gcd_one_left])
  have hu := Nat.ModEq.pow_totient (hc'.of_dvd_left (dvd_pow_self _ hk.ne_zero))
  rw [Nat.totient_prime hp] at hu
  have hf := (Nat.modEq_iff_dvd' (Nat.pow_pos hZ.le)).mp hu.symm
  have hg := Nat.dvd_gcd h hf
  rwa [Nat.pow_sub_one_gcd_pow_sub_one,(hk.coprime_iff_not_dvd.mpr hc).gcd_eq_one,pow_one] at hg

private theorem stripPlus102 {Z p k : ℕ} (hZ : 1<Z) (hp : p.Prime) (hk : k.Prime)
    (hc : ¬k∣p-1) (h : p∣Z^k+1) : p∣Z+1 := by
  have hh : p∣(Z^2)^k-1 := by
    rw [←pow_mul,mul_comm 2 k,pow_mul]
    exact h.trans (sqDv98 (Nat.one_lt_pow hk.ne_zero hZ))
  have hs := stripMinus102 (Nat.one_lt_pow (by decide : 2≠0) hZ) hp hk hc hh
  rw [show Z^2-1=(Z-1)*(Z+1) by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,pow_two]; omega] at hs
  rcases hp.dvd_mul.mp hs with hd|hd
  · have hm := (((Nat.modEq_iff_dvd' hZ.le).mpr hd).pow k).add_right 1
    rw [one_pow] at hm
    have := hm.dvd_iff (dvd_refl _)
    have h2 : p∣2 := this.mpr h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    omega
  exact hd

private theorem oldForward102 {Z W k l p : ℕ} (hZ : 1<Z) (hW : 1<W) (hl : l.Prime)
    (ok : Odd k) (s : Bool) (hc : (if s then Z+1 else Z-1).primeFactors.card=1)
    (hs : same98 (if s then Z^k+1 else Z^k-1) (if s then W^l+1 else W^l-1))
    (hp : p.Prime) (hd : p∣(if s then Z+1 else Z-1)) :
    p∣(if s then W+1 else W-1) ∨ (if s then l∣Z else l∣Z-2) := by
  by_cases hu : l∣p-1
  · right
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hc
    have hn : (if s then Z+1 else Z-1)≠0 := by split <;> omega
    have he : (∏ r ∈ (if s then Z+1 else Z-1).primeFactors,
        r^(if s then Z+1 else Z-1).factorization r) = (if s then Z+1 else Z-1) :=
      Nat.factorization_prod_pow_eq_self hn
    rw [hq,Finset.prod_singleton] at he
    have hpq := Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
    rw [hq,Finset.mem_singleton] at hpq
    subst q
    have hh := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hu).pow
      ((if s then Z+1 else Z-1).factorization p)
    rw [one_pow,he] at hh
    cases s
    · simp only [Bool.false_eq_true,if_false] at hh ⊢
      exact (Nat.modEq_iff_dvd' (by omega : 1≤Z-1)).mp hh
    · simp only [if_true] at hh ⊢
      exact (Nat.modEq_iff_dvd' (by omega : 1≤Z+1)).mp hh
  left
  have h := (hs p hp).mp (hd.trans (show
      (if s then Z+1 else Z-1) ∣ (if s then Z^k+1 else Z^k-1) by
    cases s
    · simpa using Nat.pow_sub_one_dvd_pow_sub_one Z (one_dvd k)
    · simpa using ok.nat_add_dvd_pow_add_pow Z 1))
  cases s
  · exact stripMinus102 hW hp hl hu h
  · exact stripPlus102 hW hp hl hu h

theorem slotDichotomy102 {Z W k l : ℕ} (hZ : 1<Z) (hW : 1<W)
    (hl : l.Prime) (ok : Odd k) (s : Bool)
    (hc : (if s then Z+1 else Z-1).primeFactors.card=1)
    (hd : (if s then W+1 else W-1).primeFactors.card=1)
    (hs : same98 (if s then Z^k+1 else Z^k-1) (if s then W^l+1 else W^l-1)) :
    same98 (if s then Z+1 else Z-1) (if s then W+1 else W-1) ∨
    (if s then l∣Z else l∣Z-2) := by
  by_cases h : if s then l∣Z else l∣Z-2
  · exact Or.inr h
  left
  have h1 : (if s then Z+1 else Z-1).primeFactors ⊆
      (if s then W+1 else W-1).primeFactors := by
    intro p hp
    obtain ⟨hp',hpz,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp',(oldForward102 hZ hW hl ok s hc hs hp' hpz).resolve_right h,
      by split <;> omega⟩
  have hh := Finset.eq_of_subset_of_card_le h1 (by omega)
  intro p hp
  have hx : (if s then Z+1 else Z-1)≠0 := by split <;> omega
  have hy : (if s then W+1 else W-1)≠0 := by split <;> omega
  have ht := Finset.ext_iff.mp hh p
  exact ⟨fun h => (Nat.mem_primeFactors.mp (ht.mp (Nat.mem_primeFactors.mpr ⟨hp,h,hx⟩))).2.1,
    fun h => (Nat.mem_primeFactors.mp (ht.mpr (Nat.mem_primeFactors.mpr ⟨hp,h,hy⟩))).2.1⟩

theorem oldPrime102 {Z W k : ℕ} (hZ : 1<Z) (hW : 1<W) (hk : k.Prime) (ok : Odd k)
    (s : Bool) (hc : (if s then Z+1 else Z-1).primeFactors.card=1)
    (hd : (if s then W+1 else W-1).primeFactors.card=1)
    (hs : same98 (if s then Z^k+1 else Z^k-1) (if s then W^k+1 else W^k-1)) :
    same98 (if s then Z+1 else Z-1) (if s then W+1 else W-1) ∨
    ((if s then k∣Z else k∣Z-2) ∧ (if s then k∣W else k∣W-2)) := by
  rcases slotDichotomy102 hZ hW hk ok s hc hd hs with h|h
  · exact Or.inl h
  rcases slotDichotomy102 hW hZ hk ok s hd hc (fun p hp => (hs p hp).symm) with h'|h'
  · exact Or.inl (fun p hp => (h' p hp).symm)
  exact Or.inr ⟨h,h'⟩


private theorem noOddBase102 {x y a b p : ℕ} (hx : 1<x) (hxy : x<y)
    (ho : Odd x) (h1 : same98 (x+1) (y+1))
    (hp : 1<p) (ha : 0<a) (ea : x=p^a) (eb : y=p^b) : False := by
  have hab := (Nat.pow_lt_pow_iff_right hp).mp (show p^a<p^b by omega)
  let g := Nat.gcd a b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨k,hk⟩ := (show g∣b from Nat.gcd_dvd_right a b)
  have he : g≤a := Nat.gcd_le_left _ ha
  have hkp : 1<k := by
    by_contra! h
    have h1' := Nat.mul_le_mul_left g h
    omega
  let z := p^g
  have hz : 1<z := Nat.one_lt_pow hg.ne' hp
  have ey : y=z^k := by rw [eb,hk,pow_mul]
  have hs : contained98 (z^k+1) (z^2-1) := by
    intro q hq hd
    rw [←ey] at hd
    have ha' := ((h1 q hq).mpr hd).trans (sqDv98 (by rw [ea]; exact Nat.one_lt_pow ha.ne' hp))
    have hb' := hd.trans (sqDv98 (by omega))
    rw [ea,←pow_mul,mul_comm a 2,pow_mul] at ha'
    rw [eb,←pow_mul,mul_comm b 2,pow_mul] at hb'
    change q ∣ (p^g)^2-1
    rw [←pow_mul,mul_comm g 2,pow_mul]
    exact (Nat.pow_sub_one_gcd_pow_sub_one (p^2) a b) ▸ Nat.dvd_gcd ha' hb'
  rcases plusBound98 hz hkp hs with hk2|⟨hk3,hz2⟩
  · have hga : g=a := by
      by_contra h
      obtain ⟨l,hl⟩ := (show g∣a from Nat.gcd_dvd_left a b)
      have := Nat.mul_le_mul_left g (show 2≤l by
        by_contra! hn
        interval_cases l <;> simp_all only [mul_zero,mul_one]
        omega)
      rw [hk2] at hk
      omega
    have hy : y=x^2 := by rw [ea,eb,hk,hk2,hga,pow_mul]
    have h4 : x^2%4=1 := by
      have := Nat.odd_iff.mp ho
      rw [Nat.pow_mod]
      rcases (show x%4=1 ∨ x%4=3 by omega) with h|h <;> rw [h]
    have hx2 := Nat.one_lt_pow (by decide : 2≠0) hx
    obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show (x^2+1)/2≠1 by omega)
    have hd : q∣x^2+1 := hq'.trans (Nat.div_dvd_of_dvd (by omega))
    have hu := ((h1 q hq).mpr (by rwa [hy])).trans (sqDv98 hx)
    have h2 := Nat.dvd_sub hd hu
    rw [show x^2+1-(x^2-1)=2 by omega] at h2
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
    omega
  rw [hk3,hz2] at ey
  have h2 := h1 2 Nat.prime_two
  have := Nat.odd_iff.mp ho
  omega

theorem noOldMinus102 {Z W : ℕ} (hZ : 2<Z) (hZW : Z<W) (he : 2∣Z)
    (hs : same98 Z W) (hc : (Z-1).primeFactors.card=1)
    (hr : same98 (Z-1) (W-1)) : False := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
  have h1 := (supportEq102 (by omega) (by omega) hr).symm.trans hp
  have hP := Nat.prime_of_mem_primeFactors
    (show p∈(Z-1).primeFactors by rw [hp]; simp)
  have aux {x : ℕ} (hx : 1<x) (h : x.primeFactors={p}) :
      ∃ a : ℕ, 0<a ∧ x=p^a := by
    have hh : (∏ q ∈ x.primeFactors, q ^ x.factorization q) = x :=
      Nat.factorization_prod_pow_eq_self (by omega)
    rw [h,Finset.prod_singleton] at hh
    exact ⟨_,hP.factorization_pos_of_dvd (by omega)
      (Nat.mem_primeFactors.mp (show p∈x.primeFactors by rw [h]; simp)).2.1,hh.symm⟩
  obtain ⟨a,ha,ea⟩ := aux (by omega) hp
  obtain ⟨b,_,eb⟩ := aux (by omega) h1
  apply noOddBase102 (by omega : 1<Z-1) (by omega : Z-1<W-1)
    (Nat.odd_iff.mpr (by omega)) _ hP.one_lt ha ea eb
  rwa [Nat.sub_add_cancel (by omega : 1≤Z),Nat.sub_add_cancel (by omega : 1≤W)]

end Stage102
