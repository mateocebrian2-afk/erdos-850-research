import Pure105
import Both105
import RightLoss103

namespace Stage105
open Stage95 Stage96 Stage98 Stage99 Stage103 Stage104
set_option maxHeartbeats 1500000

/-- A large rise forces separation from another position. -/
theorem high105 {x y i p : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) (hp : p.Prime)
    (ha : p∣x+i) (hv : 4*(x+i).factorization p ≤ (y+i).factorization p) : across105 x y := by
  by_contra hn
  have hd (j:ℕ) (hj:j≤2) (hne:j≠i) : x+j∣y+j := by
    by_contra hh
    obtain ⟨q,hq,hqX,hqv⟩ := witness103 (by omega : 0<x+j) (by omega : 0<y+j)
      (show ¬(x+j)^1∣(y+j)^1 by simpa)
    rw [one_mul,one_mul] at hqv
    have hu := hp.factorization_pos_of_dvd (by omega) ha
    apply hn
    refine ⟨i,j,p,q,hi,hj,hne.symm,hp,hq,ha,hqX,?_⟩
    calc
      _ < (4*(x+j).factorization q)*(x+i).factorization p := Nat.mul_lt_mul_of_pos_right (by omega) hu
      _ = 4*(x+i).factorization p*(x+j).factorization q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hv
  have hdrop : ¬x+i∣y+i := by
    intro h
    apply hn
    apply pure105 hx hxy hs
    intro j hj
    by_cases hj' : j=i
    · subst j; exact h
    exact hd j hj hj'
  have hu (j : ℕ) (hj:j≤2)(hne:j≠i) : y+j∣(x+j)^4 := by
    by_contra ht
    apply hn
    exact crossPure105 (s:=4) (t:=1) hx hxy hs hj hi hne (by decide) (by simpa) (by simpa)
  interval_cases i
  · exact rightFree103 (n:=1) hx hxy hs (by decide : 0<1) (hd 1 (by decide) (by decide))
      (by rw [pow_one,pow_one]; exact hd 2 (by decide) (by decide))
      (by rw [pow_one]; exact hu 2 (by decide) (by decide))
  · have hb : ¬y+1∣(x+1)^5 :=
      centerFive105 (k:=0) hx hxy hs (hd 0 (by decide) (by decide))
        (hd 2 (by decide) (by decide)) (by simp)
    have hl (j:ℕ) (hj:j≤2) (hne:j≠1) : (x+j)^2∣y+j := by
      by_contra ht
      exact hn (crossPure105 (s:=5) (t:=2) hx hxy hs (by decide : 1≤2) hj hne.symm
        (by decide) (by simpa) (by simpa))
    exact both105 hx hxy hs (hl 0 (by decide) (by decide)) (hl 2 (by decide) (by decide))
      (hu 0 (by decide) (by decide))
  have hl := hd 1 (by decide) (by decide)
  have hc := hu 1 (by decide) (by decide)
  have H := ((centerLoss103 (n:=1) hx hxy hs (by decide : 0<1)
    (by rw [pow_one,pow_one]; exact hl)).2 (by rw [pow_one]; exact hc)).1
  have hh : x∣y := hd 0 (by decide) (by decide)
  rw [loss103,Nat.gcd_eq_left hh,Nat.div_self hx] at H
  exact lt_irrefl _ H

end Stage105
#print axioms Stage105.high105
