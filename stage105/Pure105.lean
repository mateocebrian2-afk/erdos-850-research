import CenterFive105

/-! A gap between different positions in the case where all
multiplicities weakly increase. The definition clears denominators. -/
namespace Stage105
open Stage95 Stage96 Stage98 Stage99 Stage103 Stage104
set_option maxHeartbeats 1500000

def across105 (x y : ℕ) :=
  ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧
    (3*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p <
      (y+i).factorization p*(x+j).factorization q

private theorem floorPure105 {a b : ℕ} (ha : 1<a) (hb : 0<b) :
    ∃ k : ℕ, a^k ∣ b ∧ ¬a^(k+1) ∣ b := by
  have ht : ∃ n : ℕ, ¬a^n ∣ b := by
    refine ⟨b,?_⟩
    intro hd
    exact (Nat.lt_two_pow_self (n:=b)).not_ge
      ((Nat.pow_le_pow_left (show 2≤a by omega) _).trans (Nat.le_of_dvd hb hd))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ht ≠ 0 by
    have := Nat.find_spec ht
    intro h
    rw [h,pow_zero] at this
    exact this (one_dvd _))
  refine ⟨k,?_,by have hh := Nat.find_spec ht; rw [hk] at hh; exact hh⟩
  exact not_not.mp (Nat.find_min ht (show k<Nat.find ht by omega))

theorem crossPure105 {x y i j s t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hi : i≤2) (hj : j≤2) (hne : i≠j) (hst : t+3≤s)
    (hu : ¬(y+i)^1∣(x+i)^s) (hl : ¬(x+j)^t∣(y+j)^1) : across105 x y := by
  obtain ⟨p,hp,hp',hpv⟩ := witness103 (by omega) (by omega) hu
  obtain ⟨q,hq,hq',hqv⟩ := witness103 (by omega) (by omega) hl
  have hpX := (hs i hi p hp).mpr hp'
  have ha := hp.factorization_pos_of_dvd (by omega) hpX
  have hb := hq.factorization_pos_of_dvd (by omega) hq'
  rw [one_mul] at hpv hqv
  refine ⟨i,j,p,q,hi,hj,hne,hp,hq,hpX,hq',?_⟩
  let a := (x+i).factorization p
  let b := (x+j).factorization q
  calc
    _ < (3*b+t*b)*a := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hqv _) ha
    _ = (t+3)*a*b := by ring
    _ ≤ s*a*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hst)
    _ < _ := Nat.mul_lt_mul_of_pos_right hpv hb


theorem pure105 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hd : ∀ i : ℕ, i≤2 → x+i∣y+i) : across105 x y := by
  obtain ⟨k,hk,hk'⟩ := floorPure105 (by omega : 1<x+1) (by omega : 0<y+1)
  obtain ⟨m,hm,hm'⟩ := floorPure105 (by omega : 1<x+2) (by omega : 0<y+2)
  by_cases h : m≤k+1
  · have hh := centerFive105 hx hxy hs (hd 0 (by decide)) (hd 2 (by decide)) hk
    exact crossPure105 (s:=k+5) (t:=m+1) hx hxy hs (by decide : 1≤2) (by decide : 2≤2)
      (by decide) (by omega) (by simpa) (by simpa)
  have hh := rightFree103 (n:=m) hx hxy hs (by decide : 0<1) (hd 1 (by decide)) (by simpa)
  exact crossPure105 (s:=m+3) (t:=k+1) hx hxy hs (by decide : 2≤2) (by decide : 1≤2)
    (by decide) (by omega) hh (by simpa)
end Stage105
