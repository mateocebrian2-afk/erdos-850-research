import Mass105
import High105
import Either95

/-! No single coordinate can account for all gaps exceeding three. -/
namespace Stage105
open Stage95 Stage96 Stage98 Stage103 Stage104
set_option maxHeartbeats 1500000

theorem different105 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) : across105 x y := by
  by_contra hn
  have cap (i p : ℕ) (hi : i≤2) (hp : p.Prime) (ha : p∣x+i) :
      (y+i).factorization p < 4*(x+i).factorization p :=
    lt_of_not_ge (fun h => hn (high105 hx hxy hs hi hp ha h))
  have hv (i : ℕ) (hi : i≤2) : y+i ∣ (x+i)^5 := by
    by_contra h
    obtain ⟨p,hp,hd,hh⟩ := witness103 (by omega : 0<y+i) (by omega : 0<x+i)
      (show ¬(y+i)^1 ∣ (x+i)^5 by simpa)
    have := cap i p hi hp ((hs i hi p hp).mpr hd)
    omega
  obtain ⟨hx',ht,_⟩ := belowFive95 hx hxy hs hv
  obtain ⟨m,hm⟩ := (upperInclusion95 hxy).mp (fun i hi p hp => (hs i hi p hp).mpr)
  rw [mul_comm] at hm
  obtain ⟨i,p,hi,hp,ha,hmax⟩ := peak105 hx hxy hs
  have pos {j q : ℕ} (hq : q.Prime) (hd : q∣x+j) : 0<((x+j).factorization q:ℝ) := by
    exact_mod_cast hq.factorization_pos_of_dvd (by omega) hd
  let u := ratio105 x y i p - 3
  have he : ratio105 x y i p=3+u := by unfold u; ring
  have hu : 0≤u := by
    obtain ⟨j,q,hj,hq,hd,hv'⟩ := tripleJump103 hx hxy hs
    have hh : 3 < ratio105 x y j q := by
      exact (lt_div_iff₀ (pos hq hd)).mpr (by exact_mod_cast hv')
    linarith only [hh,hmax j q hj hq hd,he]
  have hu1 : u ≤ 1 := by
    have hh : ratio105 x y i p < 4 := (div_lt_iff₀ (pos hp ha)).mpr
      (by exact_mod_cast cap i p hi hp ha)
    linarith
  obtain ⟨l,hl,hl',h1,h2⟩ := split105 hx hi hp ha hn hu he
    (fun j q hj hq hd => (hmax j q hj hq hd).trans_eq he)
  exact exclude105 hx' hxy ht hm hs hi hl hl' hu1 h1 h2
end Stage105
