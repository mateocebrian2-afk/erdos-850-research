import StepPrime107
import RankSymbol107

/-! Five independent numbers for every match with no drop. -/
namespace Stage107
open Stage95 Stage98 Stage106
set_option maxHeartbeats 1500000

private theorem peel107 {a b d p m n : ℕ} (hp : p.Prime) (hd : 0<d) (hpd : p∣d)
    (ha : ¬p∣a) (hb : ¬p∣b) (h : a*d^m=b*d^n) : a=b ∧ m=n := by
  have ha0 : a≠0 := by rintro rfl;exact ha (dvd_zero _)
  have hb0 : b≠0 := by rintro rfl;exact hb (dvd_zero _)
  have hv := congrArg (fun z : ℕ => z.factorization p) h
  simp only [Nat.factorization_mul ha0 (pow_ne_zero _ hd.ne'),
    Nat.factorization_mul hb0 (pow_ne_zero _ hd.ne'),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ha,Nat.factorization_eq_zero_of_not_dvd hb,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,zero_add] at hv
  have hm := Nat.eq_of_mul_eq_mul_right (hp.factorization_pos_of_dvd hd.ne' hpd) hv
  subst n
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hd _) h,rfl⟩

theorem five107 {x y t J K i j k m n r s u w z : ℕ}
    (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h : (y/x)^i*((y+2)/(x+2))^j*(t+1)^k*K^m*J^n =
      (y/x)^r*((y+2)/(x+2))^s*(t+1)^u*K^w*J^z) :
    i=r ∧ j=s ∧ k=u ∧ m=w ∧ n=z := by
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨hJ,hJt,hcop,p,hp,hpk,hpe⟩ := privatePrime107 hx hxy hs hd ht hred
  obtain ⟨A,C,_,_,_,ha,hc,_,_,hsA,hsC⟩ := rowsSymbol107 hx hxy hs hm ht
  have ha' : y/x=A := by rw [ha,Nat.mul_div_cancel_left _ hx]
  have hc' : (y+2)/(x+2)=C := by rw [hc,Nat.mul_div_cancel_left _ (by omega : 0<x+2)]
  have he (l : ℕ) (hl : l.Prime) (hn : ¬l∣t+1) (a b c : ℕ) :
      ¬ l∣(y/x)^a*((y+2)/(x+2))^b*(t+1)^c := by
    rw [ha',hc']
    intro hv
    rcases hl.dvd_mul.mp hv with h1|h2
    · rcases hl.dvd_mul.mp h1 with h3|h4
      · exact hn (hsA l hl (hl.dvd_of_dvd_pow h3)).2
      exact hn (hsC l hl (hl.dvd_of_dvd_pow h4)).2
    exact hn (hl.dvd_of_dvd_pow h2)
  obtain ⟨l,hl,hlj⟩ := Nat.exists_prime_and_dvd hJ.ne'
  have hle : ¬l∣t+1 := fun hh => hl.not_dvd_one ((Nat.dvd_add_right (hlj.trans hJt)).mp hh)
  have hlk : ¬l∣K := by
    intro hh
    have := Nat.dvd_gcd hh hlj
    rw [hcop.gcd_eq_one] at this
    exact hl.not_dvd_one this
  have hne (a b c d : ℕ) : ¬l∣(y/x)^a*((y+2)/(x+2))^b*(t+1)^c*K^d :=
    fun hv => (hl.dvd_mul.mp hv).elim (he l hl hle a b c) (fun h' => hlk (hl.dvd_of_dvd_pow h'))
  obtain ⟨h',hn⟩ := peel107 hl (by omega) hlj (hne _ _ _ _) (hne _ _ _ _) h
  have hk : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  obtain ⟨h'',hw⟩ := peel107 hp hk hpk (he p hp hpe _ _ _) (he p hp hpe _ _ _) h'
  obtain ⟨hi,hj,hk'⟩ := rankSymbol107 hx hxy hs hm ht h''
  exact ⟨hi,hj,hk',hw,hn⟩
end Stage107
