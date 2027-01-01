import SmallBase100

/-! A divisor of a Mersenne number that is 1 modulo a large power
of two forces a lower bound on the complementary divisor. -/
namespace Stage100

theorem even100 {A B b c d u : ℕ} (hA : Odd A) (hB : 1<B) (h4 : B%4=1)
    (hd : 2≤d) (hc : 0<c) (hu : 2≤u) (hf : B^d=2^u*A^b+1) (hk : B^c ∣ 2^u-1) :
    4∣d ∧ 2^u≤d^2 := by
  let s := (B-1).factorization 2
  let e := d.factorization 2
  have he : u=s+e := (smallBase100 hA hB h4 hd hf).2.2
  have hs : 2≤s := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : B-1≠0)).mp
    (show 2^2 ∣ B-1 by omega)
  have hdiv : 2^s ∣ B-1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : B-1≠0)).mpr le_rfl
  have hb := Nat.le_of_dvd (show 0<B-1 by omega) hdiv
  obtain ⟨q,hq⟩ := (dvd_pow_self B hc.ne').trans hk
  have hpow : 1<2^u := Nat.one_lt_pow (by omega) (by decide)
  have hprod : 2^u=B*q+1 := by omega
  have hq' : 2^s≤q+1 := by
    apply Nat.le_of_dvd (by omega)
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hdiv q)).mp
    rw [show (B-1)*q+(q+1)=2^u by
      rw [hprod,Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left q (by omega : 0<B)
      omega]
    exact pow_dvd_pow _ (by omega)
  have hle : s+s≤u := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add,hprod]
    nlinarith only [Nat.mul_le_mul_right q (show 2^s+1≤B by omega),
      Nat.mul_le_mul_left (2^s+1) hq']
  constructor
  · exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : d≠0)).mpr
      (show 2≤e by omega)
  have he' : 2^e≤d := Nat.le_of_dvd (by omega)
    ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : d≠0)).mpr le_rfl)
  calc
    2^u ≤ 2^(e*2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^e)^2 := pow_mul _ _ _
    _ ≤ d^2 := Nat.pow_le_pow_left he' 2

end Stage100
