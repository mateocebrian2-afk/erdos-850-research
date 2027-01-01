import Shape102

/-! A match starting at an even integer with two prime divisors cannot
have both centers square. -/
namespace Stage102
open Stage98 Stage99
set_option maxHeartbeats 1500000

private theorem rootLarge102 {Z p q : ℕ} (hZ : 0<Z) (h2 : ¬2∣Z)
    (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hpZ : p∣Z^2) (hqZ : q∣Z^2) : 9<Z := by
  have hp' := hp.dvd_of_dvd_pow hpZ
  have hq' := hq.dvd_of_dvd_pow hqZ
  have h3 : 3≤p := by
    have := hp.two_le
    exact (by have ht : p≠2 := by rintro rfl; contradiction
              omega)
  have h4 : 3≤q := by
    have := hq.two_le
    exact (by have ht : q≠2 := by rintro rfl; contradiction
              omega)
  have hc := hp.coprime_iff_not_dvd.mpr (fun h => hne
    ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hl := Nat.le_of_dvd hZ (hc.mul_dvd_of_dvd_of_dvd hp' hq')
  rcases lt_or_gt_of_ne hne with h|h
  · have := Nat.mul_le_mul h3 (show 4≤q by omega)
    omega
  have := Nat.mul_le_mul (show 4≤p by omega) h4
  omega

theorem rootForm102 {x Z : ℕ} (hx : 0<x) (he : 2∣x)
    (hc : x.primeFactors.card=2) (h : x+1=Z^2) (hZ : 9<Z) :
    ∃ m : ℕ, 3≤m ∧ (Z=2^m-1 ∨ Z=2^m+1) := by
  have hp : (Z-1)*(Z+1)=x := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,←pow_two]
    omega
  obtain ⟨p,q,hne,hpq⟩ := Finset.card_eq_two.mp hc
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hx.ne'⟩
  rw [hpq] at h2
  simp only [Finset.mem_insert,Finset.mem_singleton] at h2
  have hu {l r : ℕ} (hl : l.Prime) (hr : r.Prime) (hl2 : l≠2) (hr2 : r≠2)
      (hlx : l∣x) (hrx : r∣x) : l=r := by
    have hl' := Nat.mem_primeFactors.mpr ⟨hl,hlx,hx.ne'⟩
    have hr' := Nat.mem_primeFactors.mpr ⟨hr,hrx,hx.ne'⟩
    rw [hpq] at hl' hr'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl' hr'
    omega
  have ha : (∀ {l : ℕ}, l.Prime → l∣Z-1 → l=2) ∨
      (∀ {r : ℕ}, r.Prime → r∣Z+1 → r=2) := by
    by_cases hq : ∀ l : ℕ, l.Prime → l∣Z-1 → l=2
    · exact Or.inl (fun {l} => hq l)
    push Not at hq
    obtain ⟨l,hl,hlz,hl2⟩ := hq
    right
    intro r hr hrz
    by_contra hr2
    have hlr := hu hl hr hl2 hr2
      (by rw [←hp]; exact dvd_mul_of_dvd_left hlz _)
      (by rw [←hp]; exact dvd_mul_of_dvd_right hrz _)
    subst r
    have hd := Nat.dvd_sub hrz hlz
    rw [show Z+1-(Z-1)=2 by omega] at hd
    exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hd)
  have hm {m : ℕ} (hh : 8<2^m) : 3≤m := by
    by_contra! hlt
    have := Nat.pow_le_pow_right (by decide : 0<2) hlt.le
    omega
  rcases ha with hl|hr
  · have hh := Nat.eq_prime_pow_of_unique_prime_dvd (show Z-1≠0 by omega) hl
    exact ⟨_,hm (by omega : 8<2^(Z-1).primeFactorsList.length),Or.inr (by omega)⟩
  have hh := Nat.eq_prime_pow_of_unique_prime_dvd (show Z+1≠0 by omega) hr
  exact ⟨_,hm (by omega : 8<2^(Z+1).primeFactorsList.length),Or.inl (by omega)⟩

private theorem splitExclude102 {z Z : ℕ} (hz : 2<z) (he : 2∣z)
    (hf : Z=z-1 ∨ Z=z+1) (hs : contained98 (z^2-1) Z) : False := by
  have hc : Nat.Coprime (z-1) (z+1) := by
    apply Nat.coprime_of_dvd
    intro q hq h1 h2
    have hh := Nat.dvd_sub h2 h1
    rw [show z+1-(z-1)=2 by omega] at hh
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hh
    subst q
    omega
  have h1 := sqDv98 (by omega : 1<z)
  have h2 := Nat.pow_sub_one_dvd_pow_sub_one z (one_dvd 2)
  rw [pow_one] at h2
  rcases hf with rfl|rfl
  · obtain ⟨q,hq,hqz⟩ := Nat.exists_prime_and_dvd (show z+1≠1 by omega)
    exact hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (hs q hq (hqz.trans h1)) hqz)
  obtain ⟨q,hq,hqz⟩ := Nat.exists_prime_and_dvd (show z-1≠1 by omega)
  exact hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hqz (hs q hq (hqz.trans h2)))

private theorem inSquare102 {m Z : ℕ} (hm : 0<m) (hf : Z=2^m-1 ∨ Z=2^m+1) :
    Z ∣ 2^(2*m)-1 := by
  rcases hf with rfl|rfl
  · exact Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left _ _)
  rw [mul_comm,pow_mul]
  exact sqDv98 (Nat.one_lt_pow hm.ne' (by decide : 1<2))

theorem centerForms102 {m n Z W : ℕ} (hm : 3≤m) (hn : 3≤n) (hz : 9<Z)
    (hzw : Z<W) (hz2 : ¬2∣Z) (hZ : Z=2^m-1 ∨ Z=2^m+1)
    (hW : W=2^n-1 ∨ W=2^n+1) (hs : contained98 W Z) : False := by
  have hmn : m<n := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0<2) h
    have h2 : 2∣2^m := dvd_pow_self 2 (by omega)
    have h3 : 2∣2^n := dvd_pow_self 2 (by omega)
    obtain ⟨q,hq,hqw⟩ := Nat.exists_prime_and_dvd (show W≠1 by omega)
    have hqz := hs q hq hqw
    have hd := Nat.dvd_sub hqw hqz
    rw [show W-Z=2 by omega] at hd
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
    subst q
    omega
  have hzd := inSquare102 (by omega) hZ
  rcases hW with hW|hW
  · let h := Nat.gcd n (2*m)
    have hh := Nat.gcd_pos_of_pos_left (2*m) (show 0<n by omega)
    have hs' : contained98 (2^n-1) (2^h-1) := by
      intro q hq hd
      unfold h
      rw [←Nat.pow_sub_one_gcd_pow_sub_one]
      exact Nat.dvd_gcd hd ((hs q hq (hW ▸ hd)).trans hzd)
    have hn' : n=2*m := by
      rcases lt_or_ge h n with hl|hl
      · have hk := squareIndex98 (by decide : 1<2) hh hl hs'
        rw [hk,mul_comm 2 h,pow_mul] at hs'
        have hv : 2<2^h := by
          have hp := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤h)
          omega
        exact (splitExclude102 hv (dvd_pow_self _ (by omega)) (Or.inl rfl) hs').elim
      have ht : h=n := (Nat.gcd_le_left (2*m) (by omega : 0<n)).antisymm hl
      have hd : n∣2*m := ht ▸ (show h∣2*m from Nat.gcd_dvd_right _ _)
      obtain ⟨k,hk⟩ := hd
      by_cases h1 : k=1
      · rw [h1,mul_one] at hk
        omega
      have h2 : 2≤k := by
        by_contra! ht
        rw [show k=0 by omega,mul_zero] at hk
        omega
      have := Nat.mul_le_mul_left n h2
      omega
    rw [hW,hn',mul_comm 2 m,pow_mul] at hs
    have hp := Nat.pow_le_pow_right (by decide : 0<2) hm
    exact splitExclude102 (by omega) (dvd_pow_self _ (by omega)) hZ hs
  let g := Nat.gcd m n
  have hg : 0<g := Nat.gcd_pos_of_pos_left n (by omega)
  have gl : g≤m := Nat.gcd_le_left n (by omega)
  obtain ⟨k,hk⟩ := (show g∣n from Nat.gcd_dvd_right _ _)
  have hk1 : 1<k := by
    by_contra! h
    have := Nat.mul_le_mul_left g h
    omega
  have he : W=(2^g)^k+1 := by rw [←pow_mul,←hk,hW]
  have hw := inSquare102 (by omega) (Or.inr hW : W=2^n-1 ∨ W=2^n+1)
  have h1 : contained98 ((2^g)^k+1) ((2^g)^2-1) := by
    intro q hq hd
    rw [←he] at hd
    have ht := Nat.dvd_gcd ((hs q hq hd).trans hzd) (hd.trans hw)
    rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,mul_comm 2,pow_mul] at ht
    exact ht
  rcases plusBound98 (Nat.one_lt_pow hg.ne' (by decide : 1<2)) hk1 h1 with h|⟨h,h'⟩
  · rw [h] at h1 he
    obtain ⟨q,hq,hqw⟩ := Nat.exists_prime_and_dvd (show W≠1 by omega)
    have hqz := hs q hq hqw
    have hs' := h1 q hq (he ▸ hqw)
    have ht := Nat.dvd_sub hqw hs'
    rw [show W-((2^g)^2-1)=2 by omega] at ht
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ht
    subst q
    omega
  rw [h,h'] at he
  omega

/-- An even match with two primes on the left has a nonsquare center
in at least one of the two triples. -/
theorem evenSquare102 {x y Z W : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (he : Even x)
    (hc : x.primeFactors.card=2) (hZ : x+1=Z^2) (hW : y+1=W^2) : False := by
  have hx2 := even_iff_two_dvd.mp he
  have hy2 := (hs 0 (by decide) 2 Nat.prime_two).mp hx2
  have hz2 : ¬2∣Z := by
    intro h
    have := dvd_pow h (by decide : 2≠0)
    omega
  have hw2 : ¬2∣W := by
    intro h
    have := dvd_pow h (by decide : 2≠0)
    omega
  obtain ⟨p,q,hp,hq,hne,hpx,hqx⟩ := twoPrimes98 hx hxy hs (by decide : 1≤2)
  have hpy := (hs 1 (by decide) p hp).mp hpx
  have hqy := (hs 1 (by decide) q hq).mp hqx
  rw [hZ] at hpx hqx
  rw [hW] at hpy hqy
  have hz := rootLarge102 (by by_contra! h; rw [show Z=0 by omega] at hZ; simp at hZ) hz2 hp hq hne hpx hqx
  have hw := rootLarge102 (by by_contra! h; rw [show W=0 by omega] at hW; simp at hW) hw2 hp hq hne hpy hqy
  have hc' : y.primeFactors.card=2 := by
    rwa [←supportEq102 (w:=x) (z:=y) hx (by omega) (hs 0 (by decide))]
  obtain ⟨m,hm,hm'⟩ := rootForm102 hx hx2 hc hZ hz
  obtain ⟨n,hn,hn'⟩ := rootForm102 (by omega) hy2 hc' hW hw
  have hzw : Z<W := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  apply centerForms102 hm hn hz hzw hz2 hm' hn'
  intro l hl hlw
  have hd := dvd_pow hlw (by decide : 2≠0)
  rw [←hW] at hd
  have ht := (hs 1 (by decide) l hl).mpr hd
  rw [hZ] at ht
  exact hl.dvd_of_dvd_pow ht

end Stage102
