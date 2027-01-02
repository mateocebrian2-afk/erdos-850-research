import SupportAlt112

/-! A large prime power of the joint endpoint quotient imposes a lifted
residue on the reduced numerator of the *central* entry. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

theorem liftAlt112 {u v d n H L Q q a : ℕ} (hu : 0<u) (hc : u.Coprime v)
    (ev : v=d*L) (en : n=d+u*H) (eq : d^2*Q=L*n^2+u*(n+d))
    (hq : q.Prime) (ha : 0<a) (hd : ¬q∣d) (hqE : q∣2*u+v)
    (hH : q^a∣H) (hh : ¬q^(a+1)∣H) (hQ : q^(a+1)∣Q) :
    (2*v+u)*n+u*d ≡ v*d [MOD q^(a+1)] ∧
    q^a∣2*u+v ∧ (q^(a+1)∣2*u+v ↔ q=3) := by
  have h0 := dvd_mul_of_dvd_right hQ (d^2)
  have heq : d^2*Q=L*(u*H)^2+(2*v+u)*u*H+d*(2*u+v) := by rw [eq,en,ev];ring
  have hc' : q^(a+1)∣L*(u*H)^2 := by
    apply dvd_mul_of_dvd_right
    have := pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hH u) 2
    rw [←pow_mul] at this
    exact (pow_dvd_pow q (show a+1≤a*2 by omega)).trans this
  have hh' : q^(a+1)∣(2*v+u)*u*H+d*(2*u+v) := by
    rw [heq,add_assoc,Nat.dvd_add_right hc'] at h0
    exact h0
  have hqu : ¬q∣u := by
    intro h
    have hv := (Nat.dvd_add_right (dvd_mul_of_dvd_right h 2)).mp hqE
    exact hq.not_dvd_one (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd h hv)
  have hcoeff : q∣(2*v+u)*u ↔ q=3 := by
    constructor
    · intro h
      have hh'' := (hq.dvd_mul.mp h).resolve_right hqu
      have h' := Nat.dvd_sub (dvd_mul_of_dvd_right hqE 2) hh''
      rw [show 2*(2*u+v)-(2*v+u)=3*u by omega] at h'
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp ((hq.dvd_mul.mp h').resolve_right hqu)
    intro h
    subst q
    exact dvd_mul_of_dvd_left (show 3∣2*v+u by omega) _
  refine ⟨?_,?_,?_⟩
  · rw [show (2*v+u)*n+u*d=(2*v+u)*u*H+d*(2*u+v)+v*d by rw [en];ring]
    simpa only [zero_add] using hh'.modEq_zero_nat.add_right (v*d)
  · apply ((hq.coprime_iff_not_dvd.mpr hd).pow_left a).dvd_of_dvd_mul_left
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hH _)).mp
      ((pow_dvd_pow q (show a≤a+1 by omega)).trans hh')
  · constructor
    · intro h
      have hdiv := (Nat.dvd_add_left (dvd_mul_of_dvd_right h d)).mp hh'
      apply hcoeff.mp
      by_contra hn
      exact hh (((hq.coprime_iff_not_dvd.mpr hn).pow_left _).dvd_of_dvd_mul_left hdiv)
    intro h
    have hdiv : q^(a+1)∣(2*v+u)*u*H := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul (hcoeff.mpr h) hH
    exact ((hq.coprime_iff_not_dvd.mpr hd).pow_left _).dvd_of_dvd_mul_left ((Nat.dvd_add_right hdiv).mp hh')

end Stage112
