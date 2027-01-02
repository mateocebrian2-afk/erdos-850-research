import Cross106
import Heavy96
import Exact105

/-! The two alternatives can be distinguished by the reduced denominator
alone. A sufficient escape test only examines primes in the upper block. -/
namespace Stage106
open Stage95 Stage96 Stage98 Stage103 Stage105
set_option maxHeartbeats 1500000

theorem dropDvd106 {x y i p : ℕ} (hx : 0<x) (hxy : x<y)
    (hi : i≤2) (hd : drop106 x y i p) : p∣tail95 x y 1 := by
  have ha : x+i≠0 := by omega
  have hb : y+i≠0 := by omega
  have h : p∣part95 (x+i) (y+i) 1 := by
    apply Nat.dvd_of_factorization_pos
    simp only [part95,pow_one,Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd ha hb,Finsupp.tsub_apply,Finsupp.inf_apply]
    have := hd.2.2
    omega
  unfold tail95
  interval_cases i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  exact dvd_mul_of_dvd_right h _

theorem denominator106 {x y : ℕ} (hx : 0<x) (hxy : x<y) :
    tail95 x y 1=1 ↔ monotone106 x y := by
  constructor
  · intro h i hi
    by_contra ht
    obtain ⟨p,hp⟩ := down106 hx hxy ht
    have := dropDvd106 hx hxy hi hp
    rw [h] at this
    exact hp.1.not_dvd_one this
  intro hd
  have hh (i : ℕ) (hi : i≤2) : part95 (x+i) (y+i) 1=1 := by
    rw [part95,pow_one,Nat.gcd_eq_left (hd i hi),Nat.div_self (by omega)]
  exact show tail95 x y 1=1 by
    have h0 := hh 0 (by decide)
    simp only [Nat.add_zero] at h0
    rw [tail95,h0,hh 1 (by decide),hh 2 (by decide),one_mul,one_mul]

theorem pivot106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    1<tail95 x y 1 ↔ mixed106 x y := by
  have := tailPos95 hx y 1
  rw [mixedIff106 hx hxy hs,←denominator106 hx hxy]
  omega

theorem simultaneous106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) (hd : 1<tail95 x y 1) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p≠q ∧ rise106 x y i p 3 ∧ drop106 x y j q ∧
      p∣tail95 y x 3 ∧ q∣tail95 x y 1 ∧ p*q∣y-x := by
  obtain ⟨i,j,p,q,hi,hj,hij,hpq,hp,hq⟩ := (pivot106 hx hxy hs).mp hd
  have common {k r : ℕ} (hk : k≤2) (hr : r.Prime) (ha : r∣x+k) : r∣y-x := by
    rw [show y-x=y+k-(x+k) by omega]
    exact Nat.dvd_sub ((hs k hk r hr).mp ha) ha
  exact ⟨i,j,p,q,hi,hj,hij,hpq,hp,hq,excessDvd105 hx hxy hi hp.2.2,dropDvd106 hx hxy hj hq,
    ((Nat.coprime_primes hp.1 hq.1).mpr hpq).mul_dvd_of_dvd_of_dvd
      (common hi hp.1 hp.2.1) (common hj hq.1 hq.2.1)⟩

theorem escape106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y∣y-x) (hd : 1<tail95 x y 1)
    (h : ∀ i j p q : ℕ, i≤2 → j≤2 → i≠j → p.Prime → q.Prime → p∣y+i → q∣y+j → p≠q →
      3*(x+i).factorization p<(y+i).factorization p →
      (x+j).factorization q≤(y+j).factorization q) :
    ∃ q : ℕ, Escape96 x y q := by
  by_contra hn
  have hs := matchOfNoEscape96 hxy hu hn
  obtain ⟨i,j,p,q,hi,hj,hij,hpq,hp,hq⟩ := (pivot106 hx hxy hs).mp hd
  exact hq.2.2.not_ge (h i j p q hi hj hij hp.1 hq.1 ((hs i hi p hp.1).mp hp.2.1)
    ((hs j hj q hq.1).mp hq.2.1) hpq hp.2.2)
end Stage106
