import LiftCenter107
import Residue96

/-! A prime power in the odd central step must be a square of restricted base. -/
namespace Stage107
open Stage95 Stage98 Stage106
set_option maxHeartbeats 1500000

private theorem residueCenter107 {q a Z V : ℕ} (hp : q.Prime) (hq : q≠2) (ha : 0<a)
    (he : 2*q^(3*a+1)*V+1=(q^(2*a)+2)*Z^2) :
    q%8=1 ∨ q%8=7 := by
  letI : Fact q.Prime := ⟨hp⟩
  have hh : (1:ZMod q)=2*(Z:ZMod q)^2 := by
    have hc := congrArg (fun t : ℕ => (t:ZMod q)) he
    simpa [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,ZMod.natCast_self,
      zero_pow (show 2*a≠0 by omega),zero_pow (show 3*a+1≠0 by omega)] using hc
  have hsq : IsSquare (2:ZMod q) := by
    refine ⟨2*(Z:ZMod q),?_⟩
    calc
      (2:ZMod q) = 2*1 := by ring
      _ = _ := by rw [hh];ring
  have := (ZMod.exists_sq_eq_two_iff (p:=q) hq).mp hsq
  omega

theorem oddCenter107 {x y t q p n : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x) (ht' : ¬2∣t)
    (hq : rise106 x y 1 q 6) (hp : p.Prime) (hn' : 0<n) (hn : t=p^n+2) :
    q=p ∧ n=2*(x+1).factorization p ∧ (p%8=1 ∨ p%8=7) ∧
      ∃ b : ℕ, 5*(x+1).factorization p<b ∧ y+1=(x+1)*p^b := by
  obtain ⟨B,hb,hB,he,hpr⟩ := central107 hx hxy hs hm ht
  rw [hn] at he
  have h0 : 2*B+p^n=(p^n+2)*(x+1)^2 := by omega
  have hu (r : ℕ) (hr : r.Prime) (hd : r∣B) : r=p := by
    have hd' : r∣p^n := by
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hd 2)).mp
      rw [h0]
      exact dvd_mul_of_dvd_right (dvd_pow (hpr r hr hd) (by decide)) _
    exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd')
  obtain ⟨b,hb',hb''⟩ := pureSupport98 hb hu
  have hqB : q∣B := by
    have hv := hq.2.2
    rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hv
    simpa only [pow_one] using (hq.1.pow_dvd_iff_le_factorization (by omega : B≠0)).mpr
      (show 1≤B.factorization q by omega)
  have heqp := hu q hq.1 hqB
  subst q
  have hp2 : p≠2 := by
    rintro rfl
    have := dvd_pow_self 2 hn'.ne'
    omega
  obtain ⟨Z,M,V,ha,hZ,hM,_,_,hm',hv⟩ :=
    liftCenter107 (by omega : 0<B) hB h0 hq (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hone : M=1 := by
    by_contra hm1
    obtain ⟨r,hr,hrm⟩ := Nat.exists_prime_and_dvd hm1
    have hrd : r∣p^n := by rw [hM];exact dvd_mul_of_dvd_right hrm _
    have := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrd)
    exact hm' (this ▸ hrm)
  rw [hone,mul_one] at hM
  have hne := (Nat.pow_right_injective hp.one_lt) hM
  rw [hone,hM] at hv
  refine ⟨rfl,hne,residueCenter107 hp hp2 ha hv,b,?_,by rwa [←hb'']⟩
  have h := hq.2.2
  rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,hb'',hp.factorization_pow,
    Finsupp.single_eq_same] at h
  omega
end Stage107
