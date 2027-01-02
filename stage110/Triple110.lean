import Outer110

/-! Three mutually distinct primes, each absent from every multiplier. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2300000

private theorem two110 {a b p : ℕ} (hp : p.Prime) (ha : p∣a) (hb : p∣b)
    (h : a+2=b) : p=2 := by
  subst b
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((Nat.dvd_add_right ha).mp hb)

private theorem next110 {a p : ℕ} (hp : p.Prime) (ha : p∣a) (hb : p∣a+1) : False :=
  hp.not_dvd_one ((Nat.dvd_add_right ha).mp hb)

theorem triple110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p∣x ∧ q∣x+1 ∧ r∣x+2 ∧ ¬p∣t+1 ∧ ¬q∣K ∧ ¬r∣t+1 ∧
      (p*q*r).Coprime ((y/x)*((y+1)/(x+1))*((y+2)/(x+2))) := by
  obtain ⟨hl,hr,hcl,hcr⟩ := outer110 hx hxy hs hd ht hred hX hk3 hn
  obtain ⟨p,hp,hpl⟩ := Nat.exists_prime_and_dvd hl.ne'
  obtain ⟨r,hpr,hrr⟩ := Nat.exists_prime_and_dvd hr.ne'
  have hpx : p∣x := hpl.trans restDvd110
  have hrx : r∣x+2 := hrr.trans restDvd110
  have hpe : ¬p∣t+1 := by
    intro he
    have hh := Nat.dvd_gcd hpl he
    rw [hcl.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hre : ¬r∣t+1 := by
    intro he
    have hh := Nat.dvd_gcd hrr he
    rw [hcr.gcd_eq_one] at hh
    exact hpr.not_dvd_one hh
  obtain ⟨q,hq,hqx,hqk,hqv⟩ := fixed109 hx hxy hs hd ht hred hn
  have hpq : p≠q := by rintro rfl;exact next110 hp hpx hqx
  have hqr : q≠r := by rintro rfl;exact next110 hq hqx hrx
  have hnr : p≠r := by
    rintro rfl
    have hp2 := two110 hp hpx hrx rfl
    have h1 := (restPair110 hpl).resolve_right (not_not.mpr hp2)
    have h2 := (restPair110 hrr).resolve_right (not_not.mpr hp2)
    subst p
    omega
  refine ⟨p,q,r,hp,hq,hpr,hpq,hnr,hqr,hpx,hqx,hrx,hpe,hqk,hre,?_⟩
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨A,C,ha,hc,_,hA,hC,_,_,hsa,hsc⟩ := rowsSymbol107 hx hxy hs hm ht
  obtain ⟨B,hb,hB,_,hsb⟩ := central107 hx hxy hs hm ht
  have hqB : ¬q∣B := by
    rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hqv
    intro h
    have := hq.factorization_pos_of_dvd (by omega : B≠0) h
    omega
  rw [hC,Nat.mul_div_cancel_left _ (by omega : 0<x+2),
    hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1),hA,Nat.mul_div_cancel_left _ hx]
  have noE {z : ℕ} (h : z.Prime) (he : ¬z∣t+1) (hz : ¬z∣x+1) :
      z.Coprime (A*B*C) := by
    apply h.coprime_iff_not_dvd.mpr
    intro hh
    rcases h.dvd_mul.mp hh with hab|hcc
    · rcases h.dvd_mul.mp hab with h'|h'
      · exact he (hsa _ h h').2
      exact hz (hsb _ h h')
    exact he (hsc _ h hcc).2
  have hq' : q.Coprime (A*B*C) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hh
    rcases hq.dvd_mul.mp hh with hab|hcc
    · exact next110 hq (hsa _ hq ((hq.dvd_mul.mp hab).resolve_right hqB)).1 hqx
    exact next110 hq hqx (hsc _ hq hcc).1
  exact ((noE hp hpe (next110 hp hpx)).mul_left hq').mul_left
    (noE hpr hre (fun h => next110 hpr h hrx))
end Stage110
