import EvenPower102
import SmallBase100
import Opposite100
import Mathlib.Algebra.Ring.GeomSum

/-! A mixed pair consisting of a square and an odd power. The exceptional
right endpoint would yield a power one above a power of a Mersenne number.
A smallest-prime argument excludes this without using Catalan's theorem. -/
namespace Stage102
open Stage98
set_option maxHeartbeats 2000000

private theorem nextPow102 {x k : ℕ} (hx : 0<x) (hk : 1<k) :
    x^k+1<(x+1)^k := by
  induction k, hk using Nat.le_induction with
  | base => nlinarith
  | succ k _ ih =>
    rw [pow_succ x k,pow_succ (x+1) k]
    apply lt_of_le_of_lt (by rw [add_mul,one_mul]; omega : x^k*x+1≤(x^k+1)*x)
    exact (Nat.mul_lt_mul_of_pos_right ih hx).trans_le (Nat.mul_le_mul_left _ (by omega))

private theorem smaller102 {x m k : ℕ} (hx : 1<x) (h : k≤m) :
    (x^k-1)^m ≤ (x^m-1)^k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have hh : (x^k-1)*x^r ≤ x^(k+r)-1 := by
    rw [Nat.sub_mul,one_mul,pow_add]
    have := Nat.pow_pos (by omega : 0<x) (n:=r)
    omega
  calc
    _ = (x^k-1)^k*(x^k-1)^r := pow_add _ _ _
    _ ≤ (x^k-1)^k*(x^k)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = ((x^k-1)*x^r)^k := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm k r]
    _ ≤ _ := Nat.pow_le_pow_left hh _

private theorem larger102 {x m k : ℕ} (hx : 0<x) (h : m≤k) :
    (x^k+1)^m ≤ (x^m+1)^k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have hh : x^(m+r)+1 ≤ (x^m+1)*x^r := by
    rw [add_mul,one_mul,pow_add]
    have := Nat.pow_pos hx (n:=r)
    omega
  calc
    _ ≤ ((x^m+1)*x^r)^m := Nat.pow_le_pow_left hh _
    _ = (x^m+1)^m*(x^m)^r := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm r m]
    _ ≤ (x^m+1)^m*(x^m+1)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := (pow_add _ _ _).symm

private theorem minAvoid102 {W m : ℕ} (hm : 1<m) (hw : W+1=2^m) (ho : ¬2∣W) :
    ¬ m.minFac∣W := by
  intro hd
  have hp := Nat.minFac_prime hm.ne'
  have hc := (hp.coprime_iff_not_dvd.mpr (show ¬m.minFac∣2 by
    intro ht
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht
    rw [this] at hd; exact ho hd)).symm
  have he := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at he
  have hf := (Nat.modEq_iff_dvd' (show 1≤2^(m.minFac-1) by exact Nat.pow_pos (by decide))).mp he.symm
  have hh := Nat.dvd_gcd (show m.minFac∣2^m-1 by rwa [←hw,Nat.add_sub_cancel]) hf
  have hl := hp.one_lt
  rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_eq_one_of_lt_minFac (by omega) (by omega),
    pow_one] at hh
  exact hp.not_dvd_one hh

private theorem split102 {Z l W k : ℕ} (hZ : 1<Z) (hl : l.Prime)
    (hw : ¬ l∣W) (he : Z^l=W^k+1) : ∃ C : ℕ, Z=C^k+1 := by
  let S := ∑ i ∈ Finset.range l, Z^i
  have ht := geom_sum_mul_add (Z-1) l
  rw [Nat.sub_add_cancel hZ.le,he,add_left_inj,mul_comm] at ht
  change (Z-1)*S=W^k at ht
  have hc : Nat.Coprime (Z-1) S := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hps
    have hh := (Nat.modEq_iff_dvd' hZ.le).mpr hpd
    have hsum (n : ℕ) : (∑ i ∈ Finset.range n, Z^i) ≡ n [MOD p] := by
      induction n with
      | zero => simp; exact Nat.ModEq.refl _
      | succ n ih =>
        rw [Finset.sum_range_succ]
        simpa only [one_pow] using ih.add (hh.symm.pow n)
    have hpl := Nat.modEq_zero_iff_dvd.mp ((hsum l).symm.trans hps.modEq_zero_nat)
    have hpe := (Nat.prime_dvd_prime_iff_eq hp hl).mp hpl
    subst p
    have hpd' := dvd_mul_of_dvd_left hpd S
    rw [ht] at hpd'
    exact hw (hl.dvd_of_dvd_pow hpd')
  obtain ⟨C,hC⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd (Z-1) S) from Nat.isUnit_iff.mpr hc.gcd_eq_one) ht
  exact ⟨C,by omega⟩

/-- No positive power with exponent m can be one above a nontrivial
power of 2^m-1. -/
theorem mersenneMixed102 {N W k m : ℕ} (hm : 1<m) (hk : 1<k) (hw : 1<W)
    (ho : ¬2∣W) (hW : W+1=2^m) (he : N^m=W^k+1) : False := by
  rcases le_or_gt k m with h|h
  · have hh := nextPow102 (by omega : 0<W) hk
    rw [←he,hW,←pow_mul,mul_comm m k,pow_mul] at hh
    have hn := (Nat.pow_lt_pow_iff_left (by omega : m≠0)).mp hh
    have ht := (Nat.pow_le_pow_left (by omega : N≤2^k-1) m).trans
      (smaller102 (by decide : 1<2) h)
    rw [←hW,Nat.add_sub_cancel,he] at ht
    omega
  let l := m.minFac
  have hl := Nat.minFac_prime hm.ne'
  have hlm : l≤m := Nat.minFac_le (by omega)
  obtain ⟨d,hd⟩ := Nat.minFac_dvd m
  have hN : 1<N := by
    by_contra! hle
    have hh := Nat.pow_le_pow_left hle m
    rw [one_pow] at hh
    have := Nat.pow_pos (by omega : 0<W) (n:=k)
    omega
  have hd0 : d≠0 := by intro hh; rw [hh,mul_zero] at hd; omega
  have hz : (N^d)^l=W^k+1 := by rw [←pow_mul,mul_comm d l,←hd,he]
  obtain ⟨C,hC⟩ := split102 (Nat.one_lt_pow hd0 hN) hl (minAvoid102 hm hW ho) hz
  have hC0 : 0<C := by
    by_contra! hle
    rw [show C=0 by omega,zero_pow (by omega),zero_add] at hC
    exact (Nat.one_lt_pow hd0 hN).ne hC.symm
  rw [hC] at hz
  have hh := nextPow102 (Nat.pow_pos hC0 (n:=k)) hl.one_lt
  rw [hz,add_lt_add_iff_right,←pow_mul,mul_comm k,pow_mul] at hh
  have hi := (Nat.pow_lt_pow_iff_left (by omega : k≠0)).mp hh
  have ht := larger102 hC0 (by omega : l≤k)
  rw [hz] at ht
  exact (Nat.not_succ_le_self (W^k)) (ht.trans (Nat.pow_le_pow_left hi k))


private theorem orderM102 {m b : ℕ} (hm : 3≤m) (hs : contained98 (2^m-1) (2^b-1)) :
    m∣b := by
  let g := Nat.gcd m b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b (by omega)
  have ht : contained98 (2^m-1) (2^g-1) := by
    intro q hq hd
    unfold g
    rw [←Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd hd (hs q hq hd)
  rcases lt_or_ge g m with h|h
  · have he := squareIndex98 (by decide : 1<2) hg h ht
    have hh : 2^g+1∣2^m-1 := by
      rw [he,mul_comm 2 g,pow_mul]
      exact sqDv98 (Nat.one_lt_pow hg.ne' (by decide : 1<2))
    have hz := Nat.one_lt_pow hg.ne' (by decide : 1<2)
    obtain ⟨q,hq,hqg⟩:=Nat.exists_prime_and_dvd (by omega : 2^g+1≠1)
    have hqf := ht q hq (hqg.trans hh)
    have hd := Nat.dvd_sub hqg hqf
    rw [show 2^g+1-(2^g-1)=2 by omega] at hd
    have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
    subst q
    have := dvd_pow_self 2 hg.ne'
    omega
  have he : g=m := (Nat.gcd_le_left b (by omega : 0<m)).antisymm h
  exact he ▸ (show g∣b from Nat.gcd_dvd_right _ _)


private theorem mixedDiag102 {Z W k m p c d a b : ℕ} (he : ¬2∣Z) (hf : ¬2∣W)
    (hW : 9<W) (hk : 1<k) (ok : Odd k) (hs : same98 Z W) (hpo : p≠2) (hp : p.Prime)
    (hm : 3≤m) (hw : W+1=2^m) (hc : 0<c) (hx : Z^2+1=2^c*p^a) (hy : W^k+1=2^d*p^b) :
    False := by
  have h4 : W%4=3 := by
    have := pow_dvd_pow 2 (show 2≤m by omega)
    rw [←hw] at this
    omega
  have hn : ¬2∣p := fun h => hpo ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hh := Stage100.valPlus100 (by omega : 1<W) h4 (Nat.odd_iff.mpr (by omega : p%2=1)) ok hy
  rw [hw,Nat.factorization_pow_self Nat.prime_two] at hh
  subst d
  have hZ4 : Z^2%4=1 := by
    rw [Nat.pow_mod]
    rcases (show Z%4=1∨Z%4=3 by omega) with h|h <;> rw [h]
  have hc1 : c=1 := by
    by_contra ht
    have hh : 4∣Z^2+1 := by rw [hx]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2≤c)) _
    omega
  rw [hc1,pow_one] at hx
  have hsup : contained98 W (2^b-1) := by
    intro q hq hqw
    have hz := (hs q hq).mpr hqw
    have h1 : 2*p^a ≡ 1 [MOD q] := by
      rw [←hx]
      simpa only [zero_add] using (dvd_pow hz (by decide : 2≠0)).modEq_zero_nat.add_right 1
    have h2 : (W+1)*p^b ≡ 1 [MOD q] := by
      rw [hw,←hy]
      simpa only [zero_add] using (dvd_pow hqw (by omega : k≠0)).modEq_zero_nat.add_right 1
    have hw1 : W+1 ≡ 1 [MOD q] := by simpa only [zero_add] using hqw.modEq_zero_nat.add_right 1
    have h3 := ((hw1.mul_right (p^b)).symm.trans h2)
    rw [one_mul] at h3
    have ht := h1.pow b
    rw [mul_pow,←pow_mul,mul_comm a b,pow_mul p b,one_pow] at ht
    have hv := (ht.symm.trans ((h3.pow a).mul_left (2^b)))
    rw [one_pow,mul_one] at hv
    exact (Nat.modEq_iff_dvd' (show 1≤2^b by exact Nat.pow_pos (by decide))).mp hv
  have hwb : W=2^m-1 := by omega
  rw [hwb] at hsup
  obtain ⟨t,ht⟩ := orderM102 hm hsup
  apply mersenneMixed102 (N:=2*p^t) (by omega) hk (by omega) hf hw
  rw [mul_pow,hy,ht,mul_comm m t,pow_mul]


/-- The right endpoint of a mixed square and odd-power pair cannot have
two prime divisors. No common exponent or ordering of the centers is needed. -/
theorem mixedRight102 {Z W k : ℕ} (hZ : 9<Z) (hW : 9<W) (he : ¬2∣Z) (hf : ¬2∣W)
    (hk : 1<k) (ok : Odd k) (hs : same98 Z W)
    (hp : same98 (Z^2+1) (W^k+1)) (hc : (Z^2+1).primeFactors.card=2) : False := by
  have hdiv : W+1 ∣ W^k+1 := by simpa using ok.nat_add_dvd_pow_add_pow W 1
  have hno : ¬ contained98 (W^k+1) (W+1) := by
    intro ht
    have hu := plusBound98 (by omega : 1<W) hk
      (fun p hh hz => (ht p hh hz).trans (sqDv98 (by omega)))
    have := Nat.odd_iff.mp ok
    omega
  have hc' : (W^k+1).primeFactors.card=2 := by
    rwa [←supportEq102 (by positivity) (by positivity) hp]
  obtain ⟨m,hm,hw⟩ := dyadicDivisor102 (by omega) (by positivity) (by omega) hdiv hc' hno
  obtain ⟨P,Q,a,b,c,d,hP,hQ,hne,ha,hb,hc0,hd,hx,hy⟩ :=
    twoBases102 (by positivity) (by positivity) hp hc
  have h2 : 2=P ∨ 2=Q := by
    have hZ2 := (Nat.odd_iff.mpr (by omega : Z%2=1)).pow (n:=2)
    have := Nat.odd_iff.mp hZ2
    have hh : 2∣P^a*Q^b := by rw [←hx]; omega
    rcases Nat.prime_two.dvd_mul.mp hh with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hP).mp (Nat.prime_two.dvd_of_dvd_pow h))
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hQ).mp (Nat.prime_two.dvd_of_dvd_pow h))
  rcases h2 with rfl|rfl
  · exact mixedDiag102 he hf hW hk ok hs hne.symm hQ hm hw ha hx hy
  rw [mul_comm] at hx hy
  exact mixedDiag102 he hf hW hk ok hs hne hP hm hw hb hx hy

end Stage102

