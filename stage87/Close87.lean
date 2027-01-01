import Exclusion87
import Medium87

namespace Stage87
open Real Cubic850
set_option maxHeartbeats 1400000

/-- At d=1 the bound 630 on b suffices even at the smallest allowed p.
    This argument does not require membership in Family850. -/
theorem one87 {p q b c t : ℕ} (h5 : 5 ≤ p) (hb : 630 ≤ b) (ht : t.Coprime 3)
    (hpq : p^b < q) (hy : 2^c*p^1+1=3^t*q^3) : False := by
  exact large87 h5 ht hb (by omega) hpq hy

/-- Working below w=266, the odd-prime lower bound yields c ≥ 21000.
    The gap in exponents alone handles w below 160. -/
theorem below87 {p q a b c d t u r B Q : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hb : 630 ≤ B) (hdb : d < b)
    (hpq : p^B < Q) (heq : 2^c*p^d+1=3^t*Q^3) (hu : (t:ℝ)*log 3 < 266*log p) :
    21000 ≤ c ∧ (p^d)^22 ≤ 2^c := by
  have H' := H
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb0,hd,hr,hu3,ho,ht,hx,hy⟩ := H'
  have hP := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have he : (t:ℝ)*log 3/log p * log p = (t:ℝ)*log 3 := div_mul_cancel₀ _ hP.ne'
  have h40 := floor87 H (by
    apply (div_lt_iff₀ hP).mpr
    linarith only [hu,hP]) he
  have hL := half87 H hdb.le
  have hd' : 2*d < 266 := by
    exact_mod_cast (lt_of_mul_lt_mul_right (hL.trans_lt hu) hP.le)
  have hh := enhancedGrowth87 hp.pos hL hpq heq
  constructor
  · have h2 : (2:ℕ)^(15*(3*B+d)) ≤ 2^c := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (by omega : 2^15 ≤ p) _).trans hh
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h2
    omega
  · rcases le_or_gt (160*log p) ((t:ℝ)*log 3) with hw|hw
    · exact (Nat.pow_le_pow_right (pow_pos hp.pos d) (by decide : 22 ≤ 23)).trans
        (medium87 H hdb.le hw hu)
    have hd'' : 2*d < 160 := by
      exact_mod_cast (lt_of_mul_lt_mul_right (hL.trans_lt hw) hP.le)
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right hp.pos (by omega : d*22 ≤ 3*B+d)).trans hh

/-- For odd multiples of three, the entire lower branch is confined
    to b*u < 1890. Here the prime is q, while the cubic base is q^m. -/
theorem multiple87 {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 ≤ u) (ho : Odd u) (h3 : 3 ∣ u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hdb : d < b) : b*u < 1890 := by
  by_contra! hbig
  obtain ⟨_,_,_,hcop,_,_,_,_,hpq,_,hgap,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho hx hy
  have ht3 := hcop.coprime_dvd_right h3
  obtain ⟨m,hm⟩ := h3
  have hm0 : 0 < m := by omega
  have hB : 630 ≤ b*m := by
    rw [hm,←mul_assoc,mul_comm b 3,mul_assoc] at hbig
    omega
  have hQ : p^(b*m) < q^m := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left hpq hm0.ne'
  have he : 2^c*p^d+1 = 3^t*(q^m)^3 := by
    rw [hy,←pow_mul,hm,mul_comm m 3]
  by_cases hu' : 2*u < t
  · obtain ⟨_,_,_,_,hres,_⟩ := positive_core hp hq h5 h11 ha hc hb hb0
      hd hr hu ho hu' hx hy
    by_cases hd1 : d=1
    · subst d
      exact one87 h5 hB ht3 hQ he
    have H : (p,q,a,b,c,d,t,u,r) ∈ Family850 :=
      ⟨hp,hq,h5,h11,ha,hc,hb,hb0,by omega,hr,hu,ho,hu',hx,hy⟩
    rcases le_or_gt (266*log p) ((t:ℝ)*log 3) with hw|hw
    · obtain ⟨hc',hpow⟩ := lower87 H hdb.le hw
      exact cubic87 (by omega) (Or.inl hpow) ht3 (pow_pos hq.pos _) he
    · have hpow := below87 H hB hdb hQ he hw
      exact cubic87 (by have := hpow.1; omega) (Or.inr hpow) ht3 (pow_pos hq.pos _) he
  · have h17 : 17*d ≤ b*m := by
      have := Nat.mul_le_mul_left b (show 17 ≤ m by omega)
      omega
    exact large87 h5 ht3 hB h17 hQ he

/-- No additional prime sieve is used once the stage 86 ordering
    and the bound b ≥ 630 have been supplied. -/
theorem finish87 {p q a b c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb' : 630 ≤ b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^3)
    (hdb : d < b) : False := by
  by_cases h630 : 630 ≤ d
  · exact lowerBranch87 hp hq h5 h11 ha hc hb (by omega) h630 hr ht hx hy hdb
  have hu := multiple87 hp hq h5 h11 ha hc hb (by omega) hd hr ht
    (by decide) (by decide) (by decide) hx hy hdb
  omega

/-- Full exclusion of the cubic system with 6 ∣ b. -/
theorem noCubic87 {p q a b c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^3) : False := by
  obtain ⟨hdb,_,h630,_⟩ := Stage86.residual86 hp hq h5 h11 ha hc hb hb0 hd hr ht hx hy
  exact finish87 hp hq h5 h11 ha hc hb h630 hd hr ht hx hy hdb

end Stage87
#print axioms Stage87.one87
#print axioms Stage87.below87
#print axioms Stage87.multiple87
#print axioms Stage87.finish87
#print axioms Stage87.noCubic87
