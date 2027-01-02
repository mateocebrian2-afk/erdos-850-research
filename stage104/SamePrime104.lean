import All104

/-! A separation exceeding three at two occurrences of the same
prime forces an endpoint jump at the prime 2. -/
namespace Stage104
open Stage98
set_option maxHeartbeats 1300000

theorem samePrime104 {x y i j p : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) (hj : j≤2)
    (hp : p.Prime) (ha : p∣x+i) (hb : p∣x+j)
    (hw : (3*(x+j).factorization p + (y+j).factorization p)*(x+i).factorization p <
      (y+i).factorization p*(x+j).factorization p) :
    p=2 ∧ (i=0 ∨ i=2) ∧ (y+j).factorization p=1 ∧
      4*(x+i).factorization p ≤ (y+i).factorization p ∧
      ((x+i).factorization p=1 ∨ (x+j).factorization p=1) := by
  have hn : i≠j := by
    rintro rfl
    rw [add_mul] at hw
    omega
  have h2 : p=2 := by
    have := hp.two_le
    rcases lt_or_gt_of_ne hn with h|h
    · have h' := Nat.dvd_sub hb ha
      rw [show x+j-(x+i)=j-i by omega] at h'
      have := Nat.le_of_dvd (show 0<j-i by omega) h'
      omega
    have h' := Nat.dvd_sub ha hb
    rw [show x+i-(x+j)=i-j by omega] at h'
    have := Nat.le_of_dvd (show 0 < i-j by omega) h'
    omega
  subst p
  have hia := hp.factorization_pos_of_dvd (by omega) ha
  have hja := hp.factorization_pos_of_dvd (by omega) hb
  have hjb := hp.factorization_pos_of_dvd (by omega : y+j≠0) ((hs j hj 2 hp).mp hb)
  have hv : 3*(x+i).factorization 2 < (y+i).factorization 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=(x+j).factorization 2)
    apply lt_of_le_of_lt _ hw
    rw [mul_right_comm 3]
    exact Nat.mul_le_mul_right _ (by omega)
  have h4 : 4∣y+i := (hp.pow_dvd_iff_le_factorization (by omega : y+i≠0)).mpr
    (by omega : 2≤(y+i).factorization 2)
  have ht : (y+j).factorization 2=1 := by
    by_contra! h
    have hu : 4∣y+j := (hp.pow_dvd_iff_le_factorization (by omega : y+j≠0)).mpr
      (by omega : 2≤(y+j).factorization 2)
    omega
  refine ⟨rfl,by omega,ht,?_⟩
  by_cases hu : (x+i).factorization 2=1
  · omega
  have he : 4∣x+i := (hp.pow_dvd_iff_le_factorization (by omega : x+i≠0)).mpr
    (by omega : 2≤(x+i).factorization 2)
  have ht' : (x+j).factorization 2=1 := by
    by_contra! h
    have hu' : 4∣x+j := (hp.pow_dvd_iff_le_factorization (by omega : x+j≠0)).mpr
      (by omega : 2≤(x+j).factorization 2)
    omega
  rw [ht,ht',mul_one] at hw
  omega

end Stage104
