import FifthSymbol107

/-! If the two endpoint multipliers are powers of the same coprime bases as the two factors
of T+1, the shifted parameter has a cubic upper bound. -/
namespace Stage107
open Stage98 Stage96
set_option maxHeartbeats 1800000

private theorem shrinkSymbol107 {p q a b n m k : ℕ} (hne : p.Coprime q)
    (hp' : ∀ l : ℕ, l.Prime → l∣p → l∣n) (hq' : ∀ l : ℕ, l.Prime → l∣q → l∣m)
    (h1 : p^a∣n*(n+3)) (h2 : q^b∣m*k) (hk : k+3=m) :
    p^a∣n ∨ q^b∣m := by
  by_cases h : 3∣p
  · have hh : q.Coprime k := by
      apply Nat.coprime_of_dvd
      intro r hr hrq hrk
      have hq3 := (Nat.dvd_add_right hrk).mp (show r∣k+3 by rw [hk]; exact hq' r hr hrq)
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hq3
      have := Nat.dvd_gcd h hrq
      rw [hne.gcd_eq_one] at this
      omega
    exact Or.inr ((hh.pow_left b).dvd_of_dvd_mul_right h2)
  have hh : p.Coprime (n+3) := by
    apply Nat.coprime_of_dvd
    intro r hr hrp hrd
    have hq3 := (Nat.dvd_add_right (hp' r hr hrp)).mp hrd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hq3
    exact h hrp
  exact Or.inl ((hh.pow_left a).dvd_of_dvd_mul_right h1)

theorem boundSymbol107 {x t p q a b u v : ℕ} (hx : 6≤x) (ht : 2<t)
    (hp : 1<p) (hq : 1<q) (hne : p.Coprime q)
    (hp' : ∀ l : ℕ, l.Prime → l∣p → l∣x) (hq' : ∀ l : ℕ, l.Prime → l∣q → l∣x+2)
    (he : p^a*q^b=t+1) (ha : 2*p^u=2+t*(x+1)*(x+2)) (hc : 2*q^v=2+t*(x+1)*x) :
    t≤x*(x+2)*(x+3) := by
  have hpa : p^a≤t+1 := Nat.le_of_dvd (by omega) (by rw [←he]; exact dvd_mul_right _ _)
  have hqb : q^b≤t+1 := Nat.le_of_dvd (by omega) (by rw [←he]; exact dvd_mul_left _ _)
  have h1 : t+1 ≤ p^u := by
    have := Nat.mul_le_mul_left t (show 2≤(x+1)*(x+2) by nlinarith)
    nlinarith only [ha,this]
  have h2 : t+1 ≤ q^v := by
    have := Nat.mul_le_mul_left t (show 2≤(x+1)*x by nlinarith)
    nlinarith only [hc,this]
  have hm : p^a∣p^u := pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp).mp (hpa.trans h1))
  have hn : q^b∣q^v := pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hq).mp (hqb.trans h2))
  have hpa' : p^a ∣ x*(x+3) := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hm 2)).mp
    rw [show 2*p^u+x*(x+3)=(p^a*q^b)*((x+1)*(x+2)) by rw [he,ha]; ring]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hqb' : q^b ∣ (x+2)*(x-1) := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hn 2)).mp
    have hh : 2*q^v+(x+2)*(x-1)=(p^a*q^b)*((x+1)*x) := by
      rw [he,hc]
      linarith only [congrArg ((x+2)* ·) (Nat.sub_add_cancel (by omega : 1≤x))]
    rw [hh]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hh : 0<(x+2)*(x-1) := by
    have hx' : 0<x-1 := by omega
    positivity
  have ht' : p^a*q^b ≤ x*(x+2)*(x+3) := by
    rcases shrinkSymbol107 hne hp' hq' hpa' hqb' (by omega) with h|h
    · have hq'' := Nat.le_of_dvd hh hqb'
      exact (Nat.mul_le_mul (Nat.le_of_dvd (by omega : 0<x) h)
        (hq''.trans (Nat.mul_le_mul_left (x+2) (by omega : x-1≤x+3)))).trans_eq (by ring)
    exact (Nat.mul_le_mul (Nat.le_of_dvd (by positivity : 0<x*(x+3)) hpa')
      (Nat.le_of_dvd (by omega : 0<x+2) h)).trans_eq (by ring)
  omega

end Stage107
