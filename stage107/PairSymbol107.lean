import SizeSymbol107

/-! A period and a spacing obstruction for arbitrary coprime bases. -/
namespace Stage107
open Stage98 Stage96
set_option maxHeartbeats 1600000

theorem noExponentSymbol107 {x t p q u v : ℕ} (hx : 6≤x) (ht : 2<t)
    (ht' : t≤x*(x+2)*(x+3)) (ha : 2*p^u=2+t*(x+1)*(x+2))
    (hc : 2*q^v=2+t*(x+1)*x) :
    u.gcd v<5 := by
  by_contra! h
  obtain ⟨i,hi⟩ := Nat.gcd_dvd_left u v
  obtain ⟨j,hj⟩ := Nat.gcd_dvd_right u v
  apply fifthSymbol107 (a:=p^i) (c:=q^j) hx ht ht' _ _ h
  · rw [←pow_mul,mul_comm i,←hi,ha]
  rw [←pow_mul,mul_comm j,←hj,hc]

theorem endpointExponentSymbol107 {x y A C : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ha : y=x*A) (hc : y+2=(x+2)*C) :
    ¬ IsSquare (A*C) := by
  rintro ⟨z,hz⟩
  apply distinctClasses96 hx hxy (fun i hi p hp => (hs i hi p hp).mpr)
    0 2 (by decide) (by decide)
  refine ⟨x*(x+2)*z,?_⟩
  simp only [Nat.add_zero]
  rw [hc,ha,show x*(x*A)*((x+2)*((x+2)*C))=(x*(x+2))^2*(A*C) by ring,hz]
  ring

private theorem residuePairSymbol107 {x t A : ℕ}
    (h : 2*A=2+t*x*(x+1)) : A ≡ 1 [MOD t] := by
  have hh : 2∣x*(x+1) := by
    rcases (show 2∣x ∨ 2∣x+1 by omega) with he|he
    · exact dvd_mul_of_dvd_left he _
    exact dvd_mul_of_dvd_right he _
  obtain ⟨k,hk⟩ := hh
  have ha : A=1+t*k := by linarith only [h,congrArg (t * ·) hk]
  rw [ha]
  simpa only [add_zero] using (dvd_mul_right t k).modEq_zero_nat.add_left 1

theorem pairSymbol107 {x y t p q a b u v : ℕ} (hx : 6≤x) (hxy : x<y) (ht : 2<t)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hp : 1<p) (hq : 1<q) (hne : p.Coprime q)
    (hp' : ∀ l : ℕ, l.Prime → l∣p → l∣x) (hq' : ∀ l : ℕ, l.Prime → l∣q → l∣x+2)
    (hu : 0<a) (hv : 0<b) (he : p^a*q^b=t+1)
    (h0 : y=x*p^u) (h2 : y+2=(x+2)*q^v)
    (ha : 2*p^u=2+t*(x+1)*(x+2)) (hc : 2*q^v=2+t*(x+1)*x) : False := by
  have ht' := boundSymbol107 hx ht hp hq hne hp' hq' he ha hc
  have hd := noExponentSymbol107 hx ht ht' ha hc
  have hs' := endpointExponentSymbol107 (by omega) hxy hs h0 h2
  have hodd : ¬2∣u.gcd v := by
    intro ht2
    obtain ⟨i,hi⟩ := ht2.trans (Nat.gcd_dvd_left _ _)
    obtain ⟨j,hj⟩ := ht2.trans (Nat.gcd_dvd_right _ _)
    apply hs'
    refine ⟨p^i*q^j,?_⟩
    rw [hi,hj,mul_comm 2 i,mul_comm 2 j,pow_mul,pow_mul]
    ring
  have hh : u.gcd v=1 ∨ u.gcd v=3 := by omega
  exact orderSymbol107 hp hq hne hu hv he (residuePairSymbol107 (x:=x+1) ha)
    (residuePairSymbol107 (x:=x) (by rw [hc]; ring)) hh

end Stage107
