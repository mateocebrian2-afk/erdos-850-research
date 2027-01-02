import Translated104
import Min104
import Either95

/-! All rational translates of width three. This final module uses the
    finite fifth-power certificate from Stage 95 via belowFive95. -/
namespace Stage104
open Stage95 Stage96 Stage98 Stage103
set_option maxHeartbeats 1500000

theorem absolute104 {x y n r : ℕ} (hx : 0<x) (hxy : x<y) (hr : 0<r)
    (hb : ∀ i : ℕ, i≤2 → (x+i)^n ∣ (y+i)^r ∧ (y+i)^r ∣ (x+i)^(3*r+n)) :
    False := by
  rcases le_or_gt (3*n) r with ht|ht
  · exact low104 hx hxy hr ht hb
  rcases le_or_gt r n with hu|hu
  · exact high104 hx hxy hr hu hb
  have hy := hx.trans hxy
  have hs := bandMatch104 (by omega) hr hb
  have hc (i : ℕ) (hi : i≤2) : y+i ∣ (x+i)^5 :=
    bandCeil104 (by omega) (by omega) hr (by omega : 3*r+n≤5*r) (hb i hi).2
  have hf := belowFive95 hx hxy hs hc
  rcases le_or_gt (2*n) r with hv|hv
  · have := smallStart104 hx hxy hr hv hb
    have := hf.1
    omega
  obtain ⟨i,p,hi,hp,hpx,hh⟩ := either95 hx hxy hs
  rcases hh with hh|hh
  · have he := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr (hc i hi) p
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he
    omega
  have he := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr (hb i hi).1 p
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he
  nlinarith only [he,Nat.mul_lt_mul_of_pos_left hh (show 0<n by omega),
    Nat.mul_le_mul_right ((y+i).factorization p) hv.le]

theorem width104 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧
      (3*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p <
        (y+i).factorization p*(x+j).factorization q := by
  obtain ⟨j,q,hj,hq,hq',hl⟩ := min104 hx hxy hs
  let n := (y+j).factorization q
  let r := (x+j).factorization q
  have hr : 0<r := hq.factorization_pos_of_dvd (by omega) hq'
  by_contra hn
  apply absolute104 (n:=n) hx hxy hr
  intro i hi
  constructor
  · by_contra h
    obtain ⟨p,hp,hd,hv⟩ := witness103 (by omega) (by omega) h
    exact (hl i p hi hp hd).not_gt hv
  by_contra h
  obtain ⟨p,hp,hd,hv⟩ := witness103 (by omega) (by omega) h
  rw [mul_comm r ((y+i).factorization p)] at hv
  exact hn ⟨i,j,p,q,hi,hj,hp,hq,(hs i hi p hp).mpr hd,hq',hv⟩

theorem widthEscape104 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y ∣ y-x) (hr : 0<r)
    (hb : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i →
      n*(x+i).factorization p ≤ r*(y+i).factorization p ∧
      r*(y+i).factorization p ≤ (3*r+n)*(x+i).factorization p) :
    ∃ p : ℕ, Escape96 x y p := by
  by_contra hn
  have hs := matchOfNoEscape96 hxy hu hn
  apply absolute104 (n:=n) hx hxy hr
  intro i hi
  constructor
  · by_contra h
    obtain ⟨p,hp,hd,hv⟩ := witness103 (by omega) (by omega) h
    exact (hb i hi p hp ((hs i hi p hp).mp hd)).1.not_gt hv
  by_contra h
  obtain ⟨p,hp,hd,hv⟩ := witness103 (by omega) (by omega) h
  exact (hb i hi p hp hd).2.not_gt hv
end Stage104
