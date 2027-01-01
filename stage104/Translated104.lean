import Middle104
import MidBand104
import ThreeDrop104
import CenterFour104

/-! Rational translates of a band of width three. -/
namespace Stage104
open Stage95 Stage96 Stage98 Stage103
set_option maxHeartbeats 1500000

theorem bandMatch104 {x y n r : ℕ} (hn : 0<n) (hr : 0<r)
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    ∀ i : ℕ, i≤2 → same98 (x+i) (y+i) := by
  intro i hi p hp
  constructor
  · intro hd
    exact hp.dvd_of_dvd_pow ((hd.trans (dvd_pow_self _ hn.ne')).trans (hb i hi).1)
  intro hd
  exact hp.dvd_of_dvd_pow ((hd.trans (dvd_pow_self _ hr.ne')).trans (hb i hi).2)

theorem bandFloor104 {a b k n r : ℕ} (ha : 0<a) (hb : 0<b)
    (hr : 0<r) (hk : k*r≤n) (hd : a^n ∣ b^r) :
    a^k ∣ b := by
  apply (Nat.factorization_le_iff_dvd (by positivity) hb.ne').mp
  intro p
  have he := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hd p
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he ⊢
  apply Nat.le_of_mul_le_mul_left _ hr
  nlinarith only [he,Nat.mul_le_mul_right (a.factorization p) hk]

theorem bandCeil104 {a b k n r : ℕ} (ha : 0<a) (hb : 0<b)
    (hr : 0<r) (hk : n≤k*r) (hd : b^r ∣ a^n) :
    b ∣ a^k := by
  apply (Nat.factorization_le_iff_dvd hb.ne' (by positivity)).mp
  intro p
  have he := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hd p
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he ⊢
  apply Nat.le_of_mul_le_mul_left _ hr
  nlinarith only [he,Nat.mul_le_mul_right (a.factorization p) hk]

theorem low104 {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hr : 0<r) (ht : 3*n≤r)
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    False := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · apply noCube103 hx hxy
    intro i hi
    exact bandCeil104 (by omega) (by omega) hr (by omega : 3*r+0≤3*r) (hb i hi).2
  have hs := bandMatch104 hn hr hb
  obtain ⟨m,hm⟩ := (upperInclusion95 hxy).mp (fun i hi p hp => (hs i hi p hp).mpr)
  rw [mul_comm] at hm
  obtain ⟨hu,hd,hS⟩ := powerBand104 hx hxy hn ht hs hb
  exact spreadBound104 hn ht (threeDrop104 hx hxy hs hu) (allCost104 hx hxy hm)
    hd hS (size104 hx hxy hm)

theorem smallStart104 {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hr : 0<r)
    (ht : 2*n≤r)
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    x < 13063 := by
  rcases le_total (3*n) r with hu|hu
  · exact (low104 hx hxy hr hu hb).elim
  have hn : 0<n := by omega
  have hs := bandMatch104 hn hr hb
  obtain ⟨m,hm⟩ := (upperInclusion95 hxy).mp (fun i hi p hp => (hs i hi p hp).mpr)
  rw [mul_comm] at hm
  obtain ⟨hd,hS⟩ := midBand104 hx hxy hm hn ht hu hs hb
  exact middleSharp104 hx hxy hm hd hS

theorem high104 {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hr : 0<r) (ht : r≤n)
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    False := by
  have hs := bandMatch104 (by omega) hr hb
  have hd (i : ℕ) (hi : i≤2) : x+i∣y+i := by
    simpa using bandFloor104 (by omega : 0<x+i) (by omega : 0<y+i) hr
      (show 1*r≤n by omega) (hb i hi).1
  have hh : n<r*(n/r+1) := Nat.lt_mul_div_succ n hr
  have hu : 3*r+n ≤ (n/r+4)*r := by nlinarith
  exact centerFour104 hx hxy hs (hd 0 (by decide)) (hd 2 (by decide))
    (bandFloor104 (by omega) (by omega) hr (Nat.div_mul_le_self n r) (hb 1 (by decide)).1)
    (bandCeil104 (by omega) (by omega) hr hu (hb 1 (by decide)).2)
end Stage104
