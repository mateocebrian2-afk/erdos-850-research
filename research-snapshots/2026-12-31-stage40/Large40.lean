import HomWronskian40
namespace Erdos850.N40
open Finset Nat Quintic850.N39
set_option maxHeartbeats 1500000

theorem coeffPos {n k : ℕ} (hk : k≤n) (s : Bool) : coeff n s k ≠ 0 := by
  intro H
  have E := coeffEquation hk s
  rw [H,mul_zero] at E
  exact mul_ne_zero (by unfold D5;positivity) (factorNe hk s) E.symm

theorem indicesSeparate {p r z : ℕ} (hp : 0<p) (hr : r<p) (hz : 0<z) (hzp : z<p) :
    (plusIndex p r z < r ↔ p-z≤r) ∧ (minusIndex p r z < r ↔ z≤r) := by
  unfold plusIndex minusIndex
  have E₁ : (r+z)%p = if r+z<p then r+z else r+z-p := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : p≤r+z),Nat.mod_eq_of_lt (by omega : r+z-p<p)]
  have E₂ : (r+p-z)%p = if z≤r then r-z else r+p-z := by
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod (by omega : p≤r+p-z)]
      rw [show r+p-z-p=r-z by omega,Nat.mod_eq_of_lt (by omega : r-z<p)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [E₁,E₂]
  split_ifs <;> omega

theorem topVal {p n : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hn : 1≤n)
    (hB : 5*n+1<p*p) :
    padicValNat p (coeff n true n) = (if p-rho5 p≤n%p then 1 else 0) ∧
    padicValNat p (coeff n false n) = (if rho5 p≤n%p then 1 else 0) := by
  have hD : ¬p∣D5 n := by
    unfold D5
    intro h
    have H := hp.dvd_of_dvd_pow h
    have := Nat.le_of_dvd (by decide : 0<5) H
    omega
  have C (s : Bool) := coeffVal hp hp7 hn hB (le_rfl : n≤n) hD s (coeffEquation le_rfl s)
  have hc : carry p (n%p) (n%p)=0 := by simp [carry,not_le.mpr (Nat.mod_lt n hp.pos)]
  obtain ⟨hz,hzp,_⟩ := rho5Spec hp hp7
  have I := indicesSeparate hp.pos (Nat.mod_lt n hp.pos) hz hzp
  constructor
  · simp only [C true,hc,zero_add,index5,if_true,I.1]
  · simp only [C false,hc,zero_add,index5,Bool.false_eq_true,if_false,I.2]

/-- At every prime outside R, prescribed common divisibilities of the
    evaluated and coefficient pairs are bounded by the two top valuations. -/
theorem valuationBound {p n e j : ℕ} (hp : p.Prime) {R S : ℤ}
    (hS : S≠0) (hR : ¬(p:ℤ)∣R)
    (hc : ∀ s k, k≤n → p^e∣coeff n s k)
    (ha : (p:ℤ)^j∣homogeneous n (coeff n true) R S)
    (hb : (p:ℤ)^j∣homogeneous n (coeff n false) R S) :
    e+j ≤ padicValNat p (coeff n true n)+padicValNat p (coeff n false n) := by
  letI : Fact p.Prime := ⟨hp⟩
  have HC (s : Bool) (k : ℕ) (hk : k≤n) : (p:ℤ)^e∣(coeff n s k:ℤ) := by
    exact_mod_cast hc s k hk
  have hR0 : R≠0 := by intro H; exact hR (H ▸ dvd_zero _)
  have hR' : ¬p∣R.natAbs := by
    intro H
    exact hR (Int.dvd_natAbs.mp (by exact_mod_cast H))
  have h1 := homGcdBound (d:=(p:ℤ)^e) (g:=(p:ℤ)^j) (T:=R+S) hS HC
    (by simpa using ha) (by simpa using hb)
  rw [add_sub_cancel_right,←pow_add] at h1
  have h2 := Int.natAbs_dvd_natAbs.mpr h1
  rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_pow] at h2
  have hprod : coeff n true n * coeff n false n * R.natAbs^(2*n)≠0 :=
    mul_ne_zero (mul_ne_zero (coeffPos le_rfl true) (coeffPos le_rfl false))
      (pow_ne_zero _ (by simpa using hR0))
  have H := (padicValNat_dvd_iff_le hprod).mp h2
  rw [padicValNat.mul (mul_ne_zero (coeffPos le_rfl true) (coeffPos le_rfl false))
      (pow_ne_zero _ (by simpa using hR0)),
    padicValNat.mul (coeffPos le_rfl true) (coeffPos le_rfl false)] at H
  have hZ : padicValNat p (R.natAbs^(2*n))=0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => hR' (hp.dvd_of_dvd_pow hd))
  omega

/-- Primes above sqrt(5n+1), other than primes dividing R, can contribute
    at most once to the actual evaluated pair gcd, and only if at least
    one of the two top coefficients has a p-factor. -/
theorem largeEvalCap {p n j : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hn : 1≤n)
    (hB : 5*n+1<p*p) {R S : ℤ} (hS : S≠0) (hR : ¬(p:ℤ)∣R)
    (ha : (p:ℤ)^j∣homogeneous n (coeff n true) R S)
    (hb : (p:ℤ)^j∣homogeneous n (coeff n false) R S) :
    j≤(if (rho5 p≤n%p ∨ p-rho5 p≤n%p) then 1 else 0) := by
  obtain ⟨hpv,hmv⟩ := topVal hp hp7 hn hB
  by_cases H : rho5 p≤n%p ∧ p-rho5 p≤n%p
  · have C := (largePrimeContent hp hp7 hn hB).mpr H
    have E := valuationBound (e:=1) hp hS hR
      (fun s k hk => by simpa using C s k hk) ha hb
    simp [hpv,hmv,H.1,H.2] at E ⊢
    omega
  · have E := valuationBound (e:=0) hp hS hR
      (fun s k hk => by simp) ha hb
    rw [hpv,hmv] at E
    by_cases h1 : rho5 p≤n%p <;> by_cases h2 : p-rho5 p≤n%p <;> simp [h1,h2] at H E ⊢ <;> omega

theorem capIntervals {p r : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hr : r<p) :
    (rho5 p≤r ∨ p-rho5 p≤r) ↔
      ((p%5=1 ∧ p-1≤5*r) ∨ (p%5=2 ∧ 2*p+1≤5*r) ∨
       (p%5=3 ∧ 2*p-1≤5*r) ∨ (p%5=4 ∧ p+1≤5*r)) := by
  have hn : ¬5∣p := by
    intro h; rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have hh : p%5≠0 := by intro h; exact hn (Nat.dvd_of_mod_eq_zero h)
  have he : p%5<5 := Nat.mod_lt _ (by decide)
  unfold rho5
  split_ifs with h1 h2 h3 <;> omega

end Erdos850.N40
#print axioms Erdos850.N40.topVal
#print axioms Erdos850.N40.valuationBound
#print axioms Erdos850.N40.largeEvalCap
#print axioms Erdos850.N40.capIntervals
