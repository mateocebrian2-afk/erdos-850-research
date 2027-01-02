import LiftAlt112

/-! A converse sieve for the center. For each unitary divisor d of v
the same numerator must satisfy all three residues and the support test.
The last prime power comes from both endpoint rows considered jointly. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

def radAlt112 (m : ℕ) := ∏ p ∈ m.primeFactors, p

private theorem radDvdAlt112 {m n : ℕ} (hn : 0<n)
    (h : ∀ p : ℕ, p.Prime → p∣m → p∣n) : radAlt112 m∣n := by
  refine dvd_trans (Finset.prod_dvd_prod_of_subset m.primeFactors n.primeFactors id ?_)
    (Nat.prod_primeFactors_dvd n)
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨hp',h p hp' (Nat.dvd_of_mem_primeFactors hp),hn.ne'⟩

theorem dualAlt112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ d L n q a : ℕ, 0<d ∧ 0<L ∧ d<n ∧ v=d*L ∧ d.Coprime L ∧ d.Coprime n ∧
      (y+1)*d=(x+1)*n ∧ (∀ p : ℕ, p.Prime → p∣n → p∣u-v+(v-u)) ∧
      n ≡ d [MOD u*radAlt112 L] ∧
      L*n+u ≡ v [MOD (d*radAlt112 (d*n))^2] ∧
      q.Prime ∧ ¬q∣d ∧ 0<a ∧ q^a∣2*u+v ∧ (q^(a+1)∣2*u+v ↔ q=3) ∧
      n ≡ d [MOD u*q^a] ∧ ¬q^(a+1)∣n-d ∧
      (2*v+u)*n+u*d ≡ v*d [MOD q^(a+1)] := by
  obtain ⟨g,d,n,H,L,Q,hg,hd,hdn,hH,hl,hQ,hcn,hcl,hHg,ex,ey,en,ev,eX,eY,eQ,eF,
    eg,_,_,hins,houts,hn,hout⟩ := supportAlt112 hx hxy hs hu hv hc he
  have hQH : H<Q := by
    have huH := Nat.le_mul_of_pos_left H hu
    have h1 := Nat.le_mul_of_pos_left (n+d) hu
    have h2 := Nat.le_mul_of_pos_right (u*(n+d)) (pow_pos hg 2)
    omega
  obtain ⟨q,hq,hgt⟩ : ∃ q : ℕ, q.Prime ∧ H.factorization q<Q.factorization q := by
    by_contra! h
    exact hQH.not_ge (Nat.le_of_dvd hH ((Nat.factorization_prime_le_iff_dvd
      (by omega : Q≠0) hH.ne').mp h))
  have hqQ := (hq.dvd_iff_one_le_factorization (by omega : Q≠0)).mpr (by omega)
  have hqH := houts q hq (Or.inr hqQ)
  have ha := hq.factorization_pos_of_dvd hH.ne' hqH
  let a := H.factorization q
  have hqd : ¬q∣d := fun h => hq.not_dvd_one
    (by simpa only [hHg.gcd_eq_one] using Nat.dvd_gcd hqH (hins q hq (Or.inl h)))
  have hqh : q^a∣H := Nat.ordProj_dvd _ _
  have hh : ¬q^(a+1)∣H := Nat.pow_succ_factorization_not_dvd hH.ne' hq
  have hqq : q^(a+1)∣Q := (hq.pow_dvd_iff_le_factorization (by omega : Q≠0)).mpr hgt
  have hqE := hout q hq hqQ
  obtain ⟨hres,heq,heq'⟩ := liftAlt112 hu hc ev en eF hq ha hqd hqE hqh hh hqq
  have hqu : ¬q∣u := by
    intro h
    have hv := (Nat.dvd_add_right (dvd_mul_of_dvd_right h 2)).mp hqE
    exact hq.not_dvd_one (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd h hv)
  have hradH : radAlt112 L∣H := radDvdAlt112 hH (fun p hp h => houts p hp (Or.inl h))
  have hradg : radAlt112 (d*n)∣g := radDvdAlt112 hg (fun p hp h => hins p hp (hp.dvd_mul.mp h))
  refine ⟨d,L,n,q,a,hd,hl,hdn,ev,hcl,hcn,by rw [ey,ex];ring,hn,?_,?_,hq,hqd,
    ha,heq,heq',?_,?_,hres⟩
  · rw [en]
    simpa only [add_zero] using (mul_dvd_mul_left u hradH).modEq_zero_nat.add_left d
  · have hh' : (d*radAlt112 (d*n))^2∣u*d^2*g^2 := by
      rw [mul_pow,mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hradg 2)) _
    rw [←eg]
    simpa only [zero_add] using hh'.modEq_zero_nat.add_right v
  · rw [en]
    simpa only [add_zero] using (mul_dvd_mul_left u hqh).modEq_zero_nat.add_left d
  · rw [en,Nat.add_sub_cancel_left]
    exact fun h => hh (((hq.coprime_iff_not_dvd.mpr hqu).pow_left _).dvd_of_dvd_mul_left h)

end Stage112
