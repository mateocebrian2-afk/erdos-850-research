import BridgeStrip108
import Large108
import MainSmallK108
import RisesOdd108

/-! The three cases for the 3-adic valuation of the normalized central step.
The rank statement does not require E to divide the endpoint product. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage103 Stage106 Stage107
set_option maxHeartbeats 1500000

theorem squareRank108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hc : (x+1)^2∣y+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J := by
  by_cases h9 : 9∣K
  · by_cases h3 : 3∣x+1
    · exact nineRank108 hx hxy hs hd ht hred h3 h9 hc
    exact rankStrip108 hx hxy hs hd ht hred h3 h9 hc
  exact fullSmallK108 hx hxy hs hd ht hred h9 hc

theorem splitCenter108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      (x+1).factorization p≤(y+1).factorization p ∧
      (y+1).factorization p<2*(x+1).factorization p ∧
      6*(x+1).factorization q<(y+1).factorization q := by
  have hc : ¬ (x+1)^2∣(y+1)^1 := by
    rw [pow_one]
    exact fun h => hn (squareRank108 hx hxy hs hd ht hred h)
  obtain ⟨p,hp,hpx,hv⟩ := witness103 (by omega) (by omega) hc
  obtain ⟨_,q,_,_,_,_,_,hq,_⟩ := noLoss106 hx hxy hs hd
  have hl := (Nat.factorization_le_iff_dvd (by omega : x+1≠0) (by omega : y+1≠0)).mpr
    ((denominator106 hx hxy).mp hd 1 (by decide)) p
  have hh := hq.2.2
  exact ⟨p,q,hp,hq.1,by rintro rfl;omega,hpx,hq.2.1,hl,by omega,hh⟩

theorem centerCriterion108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : monotone106 x y) (ht : 2*(y-x)=t*block95 x)
    (hred : reduced107 t J K) (hk : x+1∣K) : (x+1)^2∣y+1 := by
  obtain ⟨B,hB⟩ := hm 1 (by decide)
  have he : 2*B+t=t*(x+1)^2+2 := by
    have h : 2*y=2*x+t*(x*(x+1)*(x+2)) := by unfold block95 at ht;omega
    apply Nat.mul_left_cancel (show 0<x+1 by omega)
    linarith only [h,hB]
  rw [hB,pow_two]
  apply mul_dvd_mul_left
  have hh : x+1∣J*(x+1)^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  rcases hred with ⟨h,h'⟩|⟨ho,h,h'⟩
  · rw [h] at he
    apply (Nat.dvd_add_left hk).mp
    rwa [show B+K=J*(x+1)^2 by linarith only [he,h']]
  have hc : (x+1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by
    by_contra hn
    have hh' : 2∣K := (by omega : 2∣x+1).trans hk
    omega))
  apply hc.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_left hk).mp
  rw [h] at he
  rwa [show 2*B+K=J*(x+1)^2 by omega]
end Stage108
