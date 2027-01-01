import Pair91
import Six91
import Seven91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

private theorem peak {x y n : ℕ} (hx : 0 < x) (hxy : x < y)
    (h : ¬ ∀ i : ℕ, i≤2 → y+i ∣ 1*(x+i)^n) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ n*(x+i).factorization p < (y+i).factorization p := by
  by_contra! H
  apply h
  intro i hi
  rw [one_mul]
  have hy := hx.trans hxy
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  rw [Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · exact H i p hi hp
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

theorem overSix91 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (h : 262144*(x+1)^8 ≤ (y+1)^3) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ 6*(x+i).factorization p < (y+i).factorization p := by
  apply peak hx hxy
  intro hd
  have H := six91 hx hxy (by decide : 0 < 1) hd
  simp only [one_pow,mul_one] at H
  exact H.not_ge h

theorem overSeven91 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (h : 211*(x+1)^3 ≤ y+1) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ 7*(x+i).factorization p < (y+i).factorization p := by
  apply peak hx hxy
  intro hd
  have H := seven91 hx hxy (by decide : 0 < 1) hd
  rw [mul_one] at H
  exact H.not_ge h

/-- The rise above seven and another rise above five occur at different
    entries and are carried by different primes. -/
theorem peaks91 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (h2 : 2 ∣ y → 2 ∣ x) (h : 211*(x+1)^3 ≤ y+1) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p.Prime ∧ q.Prime ∧ p≠q ∧
      7*(x+i).factorization p < (y+i).factorization p ∧
      5*(x+j).factorization q < (y+j).factorization q := by
  have hh : 41*(x+2)^3 ≤ y := by
    have H : 41*((x-1:ℕ)+3)^3 < 211*((x-1:ℕ)+2)^3 := by
      nlinarith [Nat.zero_le ((x-1)^2),Nat.zero_le ((x-1)^3)]
    rw [show x-1+3=x+2 by omega, show x-1+2=x+1 by omega] at H
    omega
  obtain ⟨i,p,hi,hp,h7⟩ := overSeven91 hx hxy h
  obtain ⟨a,b,r,s,hab,hb,hr,hs,_,_,_,ha5,hb5⟩ := spread91 hx (hx.trans hxy) h2 hh
  have hother : ∃ j q : ℕ, j≤2 ∧ i ≠ j ∧ q.Prime ∧
      5*(x+j).factorization q < (y+j).factorization q := by
    by_cases hia : i=a
    · exact ⟨b,s,hb,by omega,hs,hb5⟩
    exact ⟨a,r,by omega,hia,hr,ha5⟩
  obtain ⟨j,q,hj,hij,hq,h5⟩ := hother
  refine ⟨i,j,p,q,hi,hj,hij,hp,hq,?_,h7,h5⟩
  rintro rfl
  have cop : (upperPart90 (x+i) (y+i)).Coprime (upperPart90 (x+j) (y+j)) := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · contradiction
    · exact adjacent91 _ _
    · exact endpoints91 h2
    · exact (adjacent91 x y).symm
    · contradiction
    · exact adjacent91 (x+1) (y+1)
    · exact (endpoints91 h2).symm
    · exact (adjacent91 (x+1) (y+1)).symm
    · contradiction
  have u := (primeExcess91 (x:=x+i) (y:=y+i) hp (by omega) (by omega)).mpr (by omega)
  have v := (primeExcess91 hp (by omega) (by omega)).mpr h5
  exact hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd u v)

end Stage91
#print axioms Stage91.peaks91
