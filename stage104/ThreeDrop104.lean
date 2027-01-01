import All104

/-! Three separate decreases force three distinct primes in the
common divisor of D and the gap and their squares in D itself. -/
namespace Stage104
open Stage95 Stage96 Stage97 Stage98 Stage103
set_option maxHeartbeats 1500000

private theorem slotDrop104 {x y i p : ℕ} (hx : 0<x) (hxy : x<y)
    (hi : i≤2) (hp : p.Prime) (ha : p∣x+i) (hb : p∣y+i)
    (hd : 2*(y+i).factorization p < (x+i).factorization p) :
    p^2∣x+i ∧ p^2∣tail95 x y 1 ∧ p∣y-x := by
  have ha0 : x+i≠0 := by omega
  have hb0 : y+i≠0 := by omega
  have hb1 := hp.factorization_pos_of_dvd hb0 hb
  have hv : p^2∣part95 (x+i) (y+i) 1 := by
    apply (hp.pow_dvd_iff_le_factorization (partPos95 (by omega) _ _).ne').mpr
    rw [part95,pow_one,Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd ha0 hb0,Finsupp.tsub_apply,Finsupp.inf_apply]
    omega
  refine ⟨(hp.pow_dvd_iff_le_factorization ha0).mpr (by omega),?_,by rw [show y-x=y+i-(x+i) by omega]; exact Nat.dvd_sub hb ha⟩
  unfold tail95
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _
  exact dvd_mul_of_dvd_right hv _

private theorem sortedDrop104 {p q r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpq : p<q) (hqr : q<r) : 30≤p*q*r := by
  have h := hp.two_le
  have hh : r≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hr
  exact Nat.mul_le_mul (Nat.mul_le_mul (show 2≤p by omega) (show 3≤q by omega)) (show 5≤r by omega)

private theorem unsortedDrop104 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) : 30≤p*q*r := by
  rcases lt_or_gt_of_ne hpq with h|h
  · rcases lt_or_gt_of_ne hqr with j|j
    · exact sortedDrop104 hp hr h j
    rcases lt_or_gt_of_ne hpr with k|k
    · rw [mul_right_comm]; exact sortedDrop104 hp hq k j
    rw [show p*q*r=r*p*q by ring]; exact sortedDrop104 hr hq k h
  rcases lt_or_gt_of_ne hpr with j|j
  · rw [mul_comm p q]; exact sortedDrop104 hq hr h j
  rcases lt_or_gt_of_ne hqr with k|k
  · rw [show p*q*r=q*r*p by ring]; exact sortedDrop104 hq hp k j
  rw [show p*q*r=r*q*p by ring]; exact sortedDrop104 hr hp k h


theorem threePowers104 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : cap104 x y) :
    ∃ B : ℕ, 30≤B ∧ B^2∣tail95 x y 1 ∧ B∣y-x := by
  rcases all104 hx hxy hs with ⟨i,p,hi,hp,ha,hv⟩|hh
  · exact False.elim ((hu i hi p hp ((hs i hi p hp).mp ha)).not_gt hv)
  have aux (i : ℕ) (hi : i≤2) : ∃ p : ℕ, p.Prime ∧ p^2∣x+i ∧ p^2∣tail95 x y 1 ∧ p∣y-x := by
    obtain ⟨p,hp,ha,hv⟩ := hh i hi
    exact ⟨p,hp,slotDrop104 hx hxy hi hp ha ((hs i hi p hp).mp ha) hv⟩
  obtain ⟨p,hp,hp0,hpD,hpd⟩ := aux 0 (by decide)
  obtain ⟨q,hq,hq1,hqD,hqd⟩ := aux 1 (by decide)
  obtain ⟨r,hr,hr2,hrD,hrd⟩ := aux 2 (by decide)
  have hne (u : ℕ) (hu' : u.Prime) (a b : ℕ) (ha : u^2∣a) (hb : u^2∣b)
      (hl : a<b) (hg : b≤a+2) : False := by
    have := Nat.le_of_dvd (show 0<b-a by omega) (Nat.dvd_sub hb ha)
    have := Nat.pow_le_pow_left hu'.two_le 2
    omega
  have hpq : p≠q := by rintro rfl; exact hne _ hp _ _ hp0 hq1 (by omega) (by omega)
  have hpr : p≠r := by rintro rfl; exact hne _ hp _ _ hp0 hr2 (by omega) (by omega)
  have hqr : q≠r := by rintro rfl; exact hne _ hq _ _ hq1 hr2 (by omega) (by omega)
  have cp {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a≠b) : a.Coprime b :=
    ha.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq ha hb).mp h))
  have cpq := cp hp hq hpq
  have cpr := (cp hp hr hpr).mul_left (cp hq hr hqr)
  refine ⟨p*q*r,unsortedDrop104 hp hq hr hpq hpr hqr,?_,
    cpr.mul_dvd_of_dvd_of_dvd (cpq.mul_dvd_of_dvd_of_dvd hpd hqd) hrd⟩
  rw [mul_pow]
  apply (cpr.pow 2 2).mul_dvd_of_dvd_of_dvd _ hrD
  rw [mul_pow]
  exact (cpq.pow 2 2).mul_dvd_of_dvd_of_dvd hpD hqD

theorem threeDrop104 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : cap104 x y) :
    30 ≤ Nat.gcd (tail95 x y 1) (y-x) := by
  obtain ⟨B,hB,hD,hd⟩ := threePowers104 hx hxy hs hu
  exact hB.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (tailPos95 hx y 1))
    (Nat.dvd_gcd ((dvd_pow_self _ (by decide : 2≠0)).trans hD) hd))

end Stage104
