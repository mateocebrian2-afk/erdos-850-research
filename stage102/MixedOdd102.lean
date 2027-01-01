import Shape102

/-! A mixed sign at the roots is impossible when the first root is
a multiple of four larger than four. The size condition excludes 4 and 8. -/
namespace Stage102
open Stage98
set_option maxHeartbeats 1500000

theorem mixedOdd102 {Z W : ℕ} (hZ : 4<Z) (hW : 2<W) (he : 4∣Z)
    (hs : same98 Z W) (hc : (Z-1).primeFactors.card=1)
    (hr : same98 (Z-1) (W+1)) : False := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
  have h1 := (supportEq102 (by omega) (by omega) hr).symm.trans hp
  have hP := Nat.prime_of_mem_primeFactors
    (show p∈(Z-1).primeFactors by rw [hp]; simp)
  have aux {x : ℕ} (hx : 1<x) (h : x.primeFactors={p}) :
      ∃ a : ℕ, 0<a ∧ x=p^a := by
    have hh : (∏ q ∈ x.primeFactors, q ^ x.factorization q) = x :=
      Nat.factorization_prod_pow_eq_self (by omega)
    rw [h,Finset.prod_singleton] at hh
    exact ⟨_,hP.factorization_pos_of_dvd (by omega)
      (Nat.mem_primeFactors.mp (show p∈x.primeFactors by rw [h]; simp)).2.1,hh.symm⟩
  obtain ⟨a,ha,ea⟩ := aux (by omega) hp
  obtain ⟨b,hb,eb⟩ := aux (by omega) h1
  let g := Nat.gcd a b
  let r := p^g
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  have hr' : 1<r := Nat.one_lt_pow hg.ne' hP.one_lt
  obtain ⟨k,hk⟩ := (show g∣a from Nat.gcd_dvd_left _ _)
  have hd : r-1∣Z-2 := by
    rw [show Z-2=p^a-1 by omega]
    exact Nat.pow_sub_one_dvd_pow_sub_one p (Nat.gcd_dvd_left _ _)
  have hw : r-1∣W := by
    rw [show W=p^b-1 by omega]
    exact Nat.pow_sub_one_dvd_pow_sub_one p (Nat.gcd_dvd_right _ _)
  have hr4 : r%4=3 := by
    have hm : r^k%4=3 := by
      rw [show r^k=p^a by rw [hk,pow_mul]]
      omega
    rw [Nat.pow_mod] at hm
    have hn : ¬2∣r := by
      intro h
      have hk0 : k≠0 := by intro hu; rw [hu,mul_zero] at hk; omega
      have ht := dvd_pow h hk0
      rw [show r^k=p^a by rw [hk,pow_mul]] at ht
      omega
    by_contra ht
    rw [show r%4=1 by omega,one_pow] at hm
    omega
  have hr3 : r=3 := by
    by_contra hn
    obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show (r-1)/2≠1 by omega)
    have hq1 : q∣r-1 := hq'.trans (Nat.div_dvd_of_dvd (by omega))
    have hqz := (hs q hq).mpr (hq1.trans hw)
    have hq2 := Nat.dvd_sub hqz (hq1.trans hd)
    rw [show Z-(Z-2)=2 by omega] at hq2
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
    omega
  have hz8 : Z%8=4 := by
    have h8 : 3^k%8=1 ∨ 3^k%8=3 := by
      clear * - k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ,Nat.mul_mod]
        rcases ih with h|h <;> rw [h] <;> decide
    rw [←hr3,show r^k=p^a by rw [hk,pow_mul]] at h8
    omega
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show Z/4≠1 by omega)
  have hqz : q∣Z := hq'.trans (Nat.div_dvd_of_dvd he)
  have hqw := (hs q hq).mp hqz
  have hqa := (show q∣p^a+1 by rwa [←ea,Nat.sub_add_cancel (by omega)]).trans
    (sqDv98 (Nat.one_lt_pow ha.ne' hP.one_lt))
  have hqb : q∣(p^b)^2-1 := by
    apply (show q∣p^b-1 by rwa [←eb,Nat.add_sub_cancel]).trans
    simpa using Nat.pow_sub_one_dvd_pow_sub_one (p^b) (one_dvd 2)
  rw [←pow_mul,mul_comm a 2,pow_mul] at hqa
  rw [←pow_mul,mul_comm b 2,pow_mul] at hqb
  have hqg := Nat.dvd_gcd hqa hqb
  rw [Nat.pow_sub_one_gcd_pow_sub_one,←pow_mul,mul_comm 2,pow_mul,
    show p^(a.gcd b)=3 from hr3] at hqg
  have ht := hq.dvd_of_dvd_pow (show q∣2^3 from hqg)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ht
  omega

end Stage102
