import SplitGap97

/-! Propagating the class of 2 to the reduced square in the other quiet slot. -/
namespace Stage98
open Stage95 Stage96 Stage97
set_option maxHeartbeats 450000

theorem squareSlot98 {a b : ℕ} (ha : 0<a) (hb : 0<b) (hw : represents96 a b 1) :
    ∃ r : ℕ, part95 a b 1 = r^2 := by
  obtain ⟨v,hv⟩ := hw
  rw [mul_one,pow_two] at hv
  obtain ⟨r,_,he,_⟩ := splitSquares96 ha hb ⟨v,hv.symm⟩
  exact ⟨r,by unfold part95; rw [pow_one]; exact Nat.div_eq_of_eq_mul_right (Nat.gcd_pos_of_pos_left b ha) he⟩

private theorem residue (z : ℕ) (hz : 0<z) (hs : splitPrimes97 z) :
    z%8=1 ∨ z%8=7 := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases h : z=1
    · omega
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    have hu := hs p hp hd
    obtain ⟨u,he⟩ := hd
    have hl := Nat.mul_le_mul_right u hp.two_le
    have hpos : 0<u := Nat.pos_of_mul_pos_left (he ▸ hz : 0<p*u)
    have hv := ih u (by omega) hpos (fun q hq h => hs q hq
      (h.trans (by rw [he]; exact dvd_mul_left _ _)))
    rw [he,Nat.mul_mod]
    rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] <;> decide

private theorem sqRes {a b : ℕ} (ha : 0<a) (hb : 0<b) (hw : represents96 a b 1)
    (h : splitPrimes97 (part95 a b 1)) : part95 a b 1 %16=1 := by
  obtain ⟨r,he⟩ := squareSlot98 ha hb hw
  have hp := partPos95 ha b 1
  rw [he] at h hp ⊢
  have hv := residue r (by by_contra! h; rw [show r=0 by omega] at hp; simp at hp)
    (fun p hh hd => h p hh (dvd_pow hd (by decide)))
  have tab : ∀ i : Fin 16, (i.val%8=1 ∨ i.val%8=7) → i.val^2%16=1 := by decide
  rw [Nat.pow_mod]
  exact tab ⟨r%16,by omega⟩ (by dsimp; omega)

private theorem divided {a b : ℕ} (h : a%8=b%8)
    (h2 : ¬8∣a) (hs : ∀ p : ℕ, p.Prime → p∣a → p%8=3 ∨ p%8=5 → False) :
    splitPrimes97 (part95 a b 1) := by
  intro p hp hd
  have hdiv : p∣a := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have ho : p≠2 := by
    intro e
    subst p
    have hg : Nat.gcd a b * part95 a b 1 = a := by
      unfold part95
      rw [pow_one,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have h4 := mul_dvd_mul (Nat.dvd_gcd hdiv (by omega : 2∣b)) hd
    rw [hg] at h4
    have h8 := mul_dvd_mul (Nat.dvd_gcd h4 (by omega : 4∣b)) hd
    rw [hg] at h8
    exact h2 h8
  have := hp.eq_two_or_odd.resolve_left ho
  by_contra ht
  exact hs p hp hdiv (by omega)

/-- If the steps agree modulo 8, the class-1 slot has both reduced terms
congruent to 1 modulo 16. -/
theorem squareSixteen98 {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hi : i≤2) (hj : j≤2) (hne : i≠j) (hh : 8∣x+i) (he : x%8=y%8)
    (hw : represents96 (x+i) (y+i) 2) (hv : represents96 (x+j) (y+j) 1) :
    part95 (x+j) (y+j) 1%16=1 ∧ part95 (y+j) (x+j) 1%16=1 := by
  have hc (p : ℕ) (hp : p.Prime) (hd : p∣x+j) (hu : p%8=3 ∨ p%8=5) : False := by
    have hy := (hs j hj p hp).mp hd
    have hg : p∣y-x := by rw [show y-x=y+j-(x+j) by omega]; exact Nat.dvd_sub hy hd
    have hi' := inertGap97 hxy hw hp hu hg
    rcases lt_or_gt_of_ne hne with hl|hl
    · have := Nat.le_of_dvd (by omega : 0<x+j-(x+i)) (Nat.dvd_sub hd hi')
      omega
    have := Nat.le_of_dvd (by omega : 0<x+i-(x+j)) (Nat.dvd_sub hi' hd)
    omega
  have hv' : represents96 (y+j) (x+j) 1 := by
    unfold represents96 at *
    rw [mul_comm (y+j)]
    exact hv
  exact ⟨sqRes (by omega) (by omega) hv (divided (by omega) (by omega) hc),
    sqRes (by omega) (by omega) hv' (divided (by omega) (by omega)
      (fun p hp hd => hc p hp ((hs j hj p hp).mpr hd)))⟩

/-- If every odd-prime odd change belongs to slot k and m is even, m
is divisible by eight. For k=1 it is divisible by sixteen. -/
theorem powerConcentrated98 {x y m k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hk : k≤2) (hq : ∀ u : ℕ, u≤2 → u≠k → ¬oddChange97 x y u) (he : 2∣m) :
    8∣m ∧ (k=1 → 16∣m) := by
  obtain ⟨i,j,hi,hj,hij,hik,hjk,hw,hv,hg,_⟩ :=
    concentration97 hx hxy hm hs hk hq
  obtain ⟨_,u,hu,_,ht⟩ := oneSpotNecessary97 hx hxy hm hs hk hq
  have hh := multiplierResidue96 hxy hm hs
  have h3 := (hs i hi 3 Nat.prime_three).mp hg.1
  have h8 : 8∣y+u := by clear * - ht he; omega
  have heq : i=u := by clear * - hi hu h3 ht; omega
  subst u
  have hxx : x%8=y%8 := by clear * - hh he; omega
  clear ht hh
  obtain ⟨hd,hn⟩ := squareSixteen98 hx hxy hs hi hj hij (by clear * - h8 hxx; omega) hxx hw hv
  have h1 : Nat.gcd (x+j) (y+j)*part95 (x+j) (y+j) 1=x+j := by
    unfold part95
    rw [pow_one,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have h2 : Nat.gcd (x+j) (y+j)*part95 (y+j) (x+j) 1=y+j := by
    unfold part95
    rw [pow_one,Nat.gcd_comm (y+j),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have hdiv : Nat.gcd (x+j) (y+j)*16∣y-x := by
    have hu : 16∣part95 (y+j) (x+j) 1-part95 (x+j) (y+j) 1 := by clear * - hd hn; omega
    have := mul_dvd_mul (dvd_refl (Nat.gcd (x+j) (y+j))) hu
    rw [Nat.mul_sub,h1,h2,Nat.add_sub_add_right] at this
    exact this
  have hr := upperRadMod96 (hx.trans hxy)
  obtain ⟨z,hz⟩ : ∃ z, upperRad95 y=2*z ∧ z%2=1 := ⟨upperRad95 y/2,by clear * - hr; omega⟩
  have h16 : 16∣y-x := (dvd_mul_left 16 _).trans hdiv
  rw [hm,hz.1,mul_left_comm] at h16
  have hz' : Nat.Coprime 2 z := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hz.2)
  have hc : Nat.Coprime 16 z := hz'.pow_left 4
  have h8m : 8∣m := (show Nat.Coprime 8 z from hz'.pow_left 3).dvd_of_dvd_mul_right
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h16)
  refine ⟨h8m,?_⟩
  intro hk1
  have hg2 : 2∣Nat.gcd (x+j) (y+j) := Nat.dvd_gcd (by clear * - hi hj hik hjk hk1 h8 hxx; omega) (by clear * - hi hj hik hjk hk1 h8; omega)
  have h32 := (mul_dvd_mul hg2 (dvd_refl 16)).trans hdiv
  rw [hm,hz.1,mul_left_comm] at h32
  exact hc.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h32)

end Stage98
