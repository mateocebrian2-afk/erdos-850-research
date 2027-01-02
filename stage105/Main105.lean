import Parity105
import Exact105
import Inactive105
import Local105

/-! A sufficient test for escape based solely on pairs of *different*
positions and *different* primes, and its interaction with the quotient. -/
namespace Stage105
open Stage95 Stage96 Stage98 Stage103 Stage104

theorem escape105 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y∣y-x)
    (h : ∀ i j p q : ℕ, i≤2 → j≤2 → i≠j → p.Prime → q.Prime → p∣y+i → q∣y+j → p≠q →
      (y+i).factorization p*(x+j).factorization q ≤
        (3*(x+j).factorization q+(y+j).factorization q)*(x+i).factorization p) :
    ∃ p : ℕ, Escape96 x y p := by
  by_contra hn
  have hs := matchOfNoEscape96 hxy hu hn
  obtain ⟨i,j,p,q,hi,hj,hij,hp,hq,ha,hb,hpq,hw⟩ := twoSites105 hx hxy hs
  exact (h i j p q hi hj hij hp hq ((hs i hi p hp).mp ha) ((hs j hj q hq).mp hb) hpq).not_gt hw

theorem paired105 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) :
    let S := tail95 y x 3
    ∃ i j p q c : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧ p≠q ∧
      (3*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p <
        (y+i).factorization p*(x+j).factorization q ∧
      0<c ∧ block95 y*c=edge96 x*S*form105 (x+1) (y+1) ∧
      (tail95 x y 1*S).gcd c ∣ 40 ∧ p∣S ∧ (5<p → ¬p∣c) ∧
      (5<q → q∣c → (y+j).factorization q=3*(x+j).factorization q) := by
  have hx6 : 6≤x := by
    obtain ⟨p,q,hp,hq,hn,ha,hb⟩ := twoPrimes98 hx hxy hs (by decide : 0≤2)
    have hd := ((Nat.coprime_primes hp hq).mpr hn).mul_dvd_of_dvd_of_dvd ha hb
    have hh : p*q≤x := Nat.le_of_dvd hx hd
    rcases lt_or_gt_of_ne hn <;> nlinarith [hp.two_le,hq.two_le]
  have hu : upperRad95 y∣y-x := (upperInclusion95 hxy).mp
    (fun i hi p hp => (hs i hi p hp).mpr)
  obtain ⟨m,hm⟩ := hu
  rw [mul_comm] at hm
  obtain ⟨c,hc,he,_,_,_,ht⟩ := commonQuotient105 hx6 hxy hm
  obtain ⟨i,j,p,q,hi,hj,hij,hp,hq,ha,hb,hpq,hw⟩ := twoSites105 hx hxy hs
  have hg : 3*(x+i).factorization p < (y+i).factorization p := by
    by_contra! h
    have h' := Nat.mul_le_mul_right ((x+j).factorization q) h
    nlinarith
  refine ⟨i,j,p,q,c,hi,hj,hij,hp,hq,ha,hb,hpq,hw,hc,he,ht,
    excessDvd105 hx hxy hi hg,?_,?_⟩
  · intro h5 hd
    exact hg.ne' (exactTriple105 hx6 hxy (by rw [hm]; exact dvd_mul_left _ _) he hi hp h5 ((hs i hi p hp).mp ha) hd)
  intro h5 hd
  exact exactTriple105 hx6 hxy (by rw [hm]; exact dvd_mul_left _ _) he hj hq h5 ((hs j hj q hq).mp hb) hd

end Stage105
