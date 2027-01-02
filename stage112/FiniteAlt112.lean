import PeriodAlt112

/-! A bounded selection test on u and v alone. The bound is for a
congruent representative, not for the actual numerator. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

def modulusAlt112 (u d L q a : ℕ) :=
  (u*q^(a+1))*(radAlt112 L*(d*radAlt112 d)^2)

private theorem shrinkAlt112 {D u d L n q a : ℕ}
    (hD : 0<D) (hu : 0<u) (hd : 0<d) (hl : 0<L) (hdn : d<n)
    (hcn : d.Coprime n) (hq : q.Prime) (hqd : ¬q∣d) (ha : 0<a)
    (hs : ∀ p : ℕ, p.Prime → p∣n → p∣D)
    (h1 : n ≡ d [MOD u*radAlt112 L]) (h2 : n ≡ d [MOD u*q^a]) :
    ∃ t : ℕ, 0<t ∧ t∣D^(modulusAlt112 u d L q a).totient ∧
      t ≡ n [MOD modulusAlt112 u d L q a] := by
  have hrL := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd L) hl
  have hrd := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd d) hd
  have hqp := hq.pos
  have hM : 0<modulusAlt112 u d L q a := by
    unfold modulusAlt112 radAlt112
    positivity
  have hcu : n.Coprime (u*radAlt112 L) := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpu
    have hpd := (h1.dvd_iff hpu).mp hpn
    exact hp.not_dvd_one (by simpa only [hcn.gcd_eq_one] using Nat.dvd_gcd hpd hpn)
  have hcq : q.Coprime n := hq.coprime_iff_not_dvd.mpr
    (fun h => hqd ((h2.dvd_iff (dvd_mul_of_dvd_right (dvd_pow_self _ ha.ne') u)).mp h))
  have hcd : n.Coprime (d*radAlt112 d) :=
    hcn.symm.mul_right (Nat.Coprime.of_dvd_right (Nat.prod_primeFactors_dvd d) hcn.symm)
  refine periodAlt112 hD hM (by omega : 0<n) ?_ hs
  exact ((Nat.Coprime.of_dvd_right (dvd_mul_right _ _) hcu).mul_right
    (hcq.symm.pow_right _)).mul_right
    ((Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hcu).mul_right (hcd.pow_right _))

theorem finiteAlt112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ d L q a t : ℕ, 0<d ∧ 0<L ∧ v=d*L ∧ d.Coprime L ∧
      q.Prime ∧ ¬q∣d ∧ 0<a ∧ q^a∣2*u+v ∧ (q^(a+1)∣2*u+v ↔ q=3) ∧
      0<t ∧ t∣(u-v+(v-u))^(modulusAlt112 u d L q a).totient ∧
      t ≡ d [MOD u*radAlt112 L] ∧ L*t+u ≡ v [MOD (d*radAlt112 d)^2] ∧
      t ≡ d [MOD u*q^a] ∧ ¬t ≡ d [MOD q^(a+1)] ∧
      (2*v+u)*t+u*d ≡ v*d [MOD q^(a+1)] := by
  obtain ⟨d,L,n,q,a,hd,hl,hdn,ev,hcl,hcn,_,hpn,h1,h2,hq,hqd,ha,hQ,hQ',h3,h4,h5⟩ :=
    dualAlt112 hx hxy hs hu hv hc he
  have hD : 0<u-v+(v-u) := by have := (cube111 hx hxy hs hu hv he).1;omega
  obtain ⟨t,ht,htD,htn⟩ := shrinkAlt112 hD hu hd hl hdn hcn hq hqd ha hpn h1 h3
  have hrd : radAlt112 d∣radAlt112 (d*n) := by
    apply Finset.prod_dvd_prod_of_subset _ _ id
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _,by exact (Nat.mul_pos hd (by omega : 0<n)).ne'⟩
  have hnt := htn.of_dvd (show q^(a+1)∣modulusAlt112 u d L q a from
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  refine ⟨d,L,q,a,t,hd,hl,ev,hcl,hq,hqd,ha,hQ,hQ',ht,htD,?_,?_,?_,?_,?_⟩
  · exact (htn.of_dvd (Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _))).trans h1
  · have hM : (d*radAlt112 d)^2∣modulusAlt112 u d L q a :=
      dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    exact (((htn.of_dvd hM).mul_left L).add_right u).trans
      (h2.of_dvd (pow_dvd_pow_of_dvd (mul_dvd_mul_left d hrd) 2))
  · exact (htn.of_dvd (dvd_mul_of_dvd_left
      (mul_dvd_mul_left u (pow_dvd_pow q (show a≤a+1 by omega))) _)).trans h3
  · intro h
    exact h4 ((Nat.modEq_iff_dvd' hdn.le).mp (h.symm.trans hnt))
  exact ((hnt.mul_left (2*v+u)).add_right (u*d)).trans h5

end Stage112
