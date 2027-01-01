import Main79

namespace Stage82
open Cubic850
set_option maxHeartbeats 2200000

/-- An odd multiplier between 2 and 35 has a prime divisor between 3
    and 31. This applies to every period dividing the shift. -/
theorem smooth82 {t k : ℕ} (ht : (t-3)%4=2)
    (hs : ∀ l : ℕ, l.Prime → 3≤l → l≤31 → ¬l∣t-3)
    (hd : 2*k∣t-3) (hk : 0<k) (hk' : k≤35) : k=1 := by
  by_contra hn
  obtain ⟨l,hprime,hl⟩ := Nat.exists_prime_and_dvd hn
  have h2 : l ≠ 2 := by
    intro he
    rw [he] at hl
    have H : 4∣t-3 := (Nat.mul_dvd_mul_left 2 hl).trans hd
    omega
  have hlow : 3≤l := by have := hprime.two_le; omega
  have hhigh := (Nat.le_of_dvd hk hl).trans hk'
  have bound : ∀ i : Fin 36, i.val.Prime → i.val ≤31 := by decide +kernel
  exact hs l hprime hlow (bound ⟨l,by omega⟩ hprime)
    (hl.trans ((dvd_mul_left k 2).trans hd))

/-- The minimum dyadic valuation of t−3 determines c. Since d is odd,
    the second equation then fixes the residue of p modulo three. -/
theorem cThree82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hca : c<a) (ht : (t-3)%4=2) : c=3 ∧ p%3=1 := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := h
  obtain ⟨_,_,_,_,hd6,_,_,_,htwo,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho htu hx hy
  rw [min_eq_right hca.le] at htwo
  have hc' : c=3 := by
    by_contra hn
    have h4 : 4∣t-3 := (Nat.pow_dvd_pow 2 (show 2≤c-2 by omega)).trans htwo
    omega
  refine ⟨hc',?_⟩
  have hn : ¬ 3∣p := fun h3 => (hp.eq_one_or_self_of_dvd 3 h3).elim (by omega) (by omega)
  have he : p^2 ≡ 1 [MOD 3] := by
    have hp3 : p%3=1 ∨ p%3=2 := by omega
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    rcases hp3 with h3|h3 <;> rw [h3]
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  obtain ⟨m,hm⟩ := hodd
  have hdp : p^d ≡ p [MOD 3] := by
    rw [hm,pow_succ,pow_mul]
    simpa using (he.pow m).mul_right p
  have hd3 : 3∣2^c*p^d+1 := by
    rw [hy]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  rw [hc',Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,hdp] at hd3
  have hp3 : p%3=1 ∨ p%3=2 := by omega
  rcases hp3 with h3|h3
  · exact h3
  · rw [h3] at hd3
    contradiction

end Stage82

#print axioms Stage82.smooth82
#print axioms Stage82.cThree82
