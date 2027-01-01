import Growth103
import Uniform103

/-! A pair of primes with multiplicity ratios more than two apart. -/
namespace Stage103
open Stage98
set_option maxHeartbeats 1500000

theorem pair103 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ ((i=2 ∧ j=2) ∨ j=1) ∧
      p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+j ∧ p≠q ∧
      (2*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p <
        (y+i).factorization p*(x+j).factorization q := by
  by_cases hc : x+1∣y+1
  · obtain ⟨_,q,_,hq,_,hmin,_⟩ := uniformSlopes103 hx hxy hs (by decide : 2≤2)
    obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hqX := (hs 2 (by decide) q hq').mpr hd
    let a := (x+2).factorization
    let b := (y+2).factorization
    let n := b q/a q
    have ha : 0<a q := hq'.factorization_pos_of_dvd (by omega) hqX
    have hl : (x+2)^n ∣ (y+2)^1 := by
      by_contra ht
      obtain ⟨u,hu,hu',hv⟩ := witness103 (by omega) (by omega) ht
      rw [one_mul] at hv
      have hh := (hmin u (Nat.mem_primeFactors.mpr
        ⟨hu,(hs 2 (by decide) u hu).mp hu',by omega⟩)).2
      have hs' : n*a q≤b q := Nat.div_mul_le_self _ _
      apply (not_lt_of_ge hh)
      calc
        a q*b u < a q*(n*a u) := Nat.mul_lt_mul_of_pos_left hv ha
        _ = a u*(n*a q) := by ring
        _ ≤ a u*b q := Nat.mul_le_mul_left _ hs'
    have h := rightFree103 hx hxy hs (by decide : 0<1) hc hl
    obtain ⟨p,hp,hp',hh⟩ := witness103 (by omega) (by omega) h
    rw [one_mul] at hh
    have hpX := (hs 2 (by decide) p hp).mpr hp'
    have ha' : 0<a p := hp.factorization_pos_of_dvd (by omega) hpX
    have hq'': b q < (n+1)*a q := by
      rw [add_mul,one_mul]
      have h1 := Nat.mod_add_div (b q) (a q)
      have := Nat.mod_lt (b q) ha
      unfold n
      rw [mul_comm]
      omega
    have hres : (2*a q+b q)*a p < b p*a q := by
      calc
        _ < (2*a q+(n+1)*a q)*a p :=
          Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hq'' _) ha'
        _ = (n+3)*a p*a q := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_right hh ha
    refine ⟨2,2,p,q,by decide,by decide,Or.inl ⟨rfl,rfl⟩,hp,hq',hpX,hqX,?_,hres⟩
    rintro rfl
    rw [add_mul] at hres
    omega
  obtain ⟨q,hq,hq',hv⟩ := witness103 (by omega : 0<x+1) (by omega : 0<y+1)
    (show ¬(x+1)^1∣(y+1)^1 by simpa)
  rw [one_mul,one_mul] at hv
  obtain ⟨i,p,hi,hp,hp',hh⟩ := tripleJump103 hx hxy hs
  have ha := hp.factorization_pos_of_dvd (by omega) hp'
  have hb := hq.factorization_pos_of_dvd (by omega) hq'
  refine ⟨i,1,p,q,hi,by decide,Or.inr rfl,hp,hq,hp',hq',?_,?_⟩
  · rintro rfl
    have hu := hp.one_lt
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact hp.not_dvd_one ((Nat.dvd_add_right hp').mp hq')
    · omega
    exact hp.not_dvd_one ((Nat.dvd_add_right hq').mp hp')
  calc
    _ < 3*(x+1).factorization q*(x+i).factorization p :=
      Nat.mul_lt_mul_of_pos_right (by omega) ha
    _ = 3*(x+i).factorization p*(x+1).factorization q := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hh hb

end Stage103
