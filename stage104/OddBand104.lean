import All104

/-! If only the prime two witnesses a large separation, all odd
prime multiplicities lie in a constrained interval. -/
namespace Stage104
open Stage98
set_option maxHeartbeats 1300000

def apart104 (x y : ℕ) :=
  ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧ p≠q ∧
    (3*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p <
      (y+i).factorization p*(x+j).factorization q

theorem oddBand104 {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) (hj : j≤2)
    (ha : 2∣x+i) (hb : 2∣x+j)
    (hg : 4*(x+i).factorization 2 ≤ (y+i).factorization 2)
    (hl : (y+j).factorization 2=1) (hn : ¬apart104 x y) :
    ∀ k p : ℕ, k≤2 → p.Prime → p≠2 →
      (x+k).factorization p ≤ (y+k).factorization p ∧
      (y+k).factorization p ≤ 4*(x+k).factorization p ∧
      (6*(x+i).factorization 2 ≤ (y+i).factorization 2 →
        3*(x+k).factorization p ≤ (y+k).factorization p) := by
  have _hy := hx.trans hxy
  intro k p hk hp hp2
  by_cases hd : p∣x+k
  · have hia := Nat.prime_two.factorization_pos_of_dvd (by omega : x+i ≠ 0) ha
    have hjb := Nat.prime_two.factorization_pos_of_dvd (by omega : x+j ≠ 0) hb
    have hi' : (y+i).factorization 2*(x+k).factorization p ≤
        (3*(x+k).factorization p + (y+k).factorization p)*(x+i).factorization 2 :=
      le_of_not_gt (fun h => hn ⟨i,k,2,p,hi,hk,Nat.prime_two,hp,ha,hd,hp2.symm,h⟩)
    have hj' : (y+k).factorization p*(x+j).factorization 2 ≤
        (3*(x+j).factorization 2 + (y+j).factorization 2)*(x+k).factorization p :=
      le_of_not_gt (fun h => hn ⟨k,j,p,2,hk,hj,hp,Nat.prime_two,hd,hb,hp2,h⟩)
    have lower (c : ℕ) (hc : c*(x+i).factorization 2 ≤ (y+i).factorization 2) :
        c*(x+k).factorization p ≤ 3*(x+k).factorization p + (y+k).factorization p := by
      apply Nat.le_of_mul_le_mul_right _ hia
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right _ hc).trans hi'
    refine ⟨by have := lower 4 hg; omega,?_,fun h => by have := lower 6 h; omega⟩
    apply Nat.le_of_mul_le_mul_right _ hjb
    rw [mul_right_comm 4]
    exact hj'.trans (Nat.mul_le_mul_right _ (by omega))
  have he : ¬p∣y+k := mt (hs k hk p hp).mpr hd
  rw [Nat.factorization_eq_zero_of_not_dvd hd,Nat.factorization_eq_zero_of_not_dvd he]
  simp
end Stage104
