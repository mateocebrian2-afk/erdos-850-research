import Integral39
import Mathlib.RingTheory.Int.Basic
namespace Quintic850.N39
open Finset Nat
set_option maxHeartbeats 1000000

def goodPrimes (n : ℕ) : Finset ℕ :=
  (range (2*n+1)).filter (fun p => p.Prime ∧ 7≤p ∧ 5*n+1<p*p ∧
    rho5 p≤n%p ∧ p-rho5 p≤n%p)

def G5 (n : ℕ) : ℕ := ∏ p ∈ goodPrimes n,p

theorem productDvd {S : Finset ℕ} {C : ℕ} (hP : ∀ p∈S, p.Prime)
    (hC : ∀ p∈S, p∣C) : (∏ p ∈ S,p)∣C := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [prod_insert hpS]
    have hp := hP p (mem_insert_self _ _)
    have hS : ∀ q∈S,q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hC' : ∀ q∈S,q∣C := fun q hq => hC q (mem_insert_of_mem hq)
    have hnd : ¬ p∣∏ q ∈ S,q := by
      intro hd
      obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finset_prod_iff (fun q : ℕ => q)).mp hd
      rcases (Nat.dvd_prime (hS q hq)).mp hpq with h|h
      · have := hp.two_le;omega
      · exact hpS (h ▸ hq)
    exact (hp.coprime_iff_not_dvd.mpr hnd).mul_dvd_of_dvd_of_dvd
      (hC p (mem_insert_self _ _)) (ih hS hC')

theorem GdivCoeff {n k : ℕ} (hn : 1≤n) (hk : k≤n) (s : Bool) :
    G5 n∣coeff n s k := by
  apply productDvd (fun p hp => (mem_filter.mp hp).2.1)
  intro p hp
  obtain ⟨hP,h7,hB,H⟩ := (mem_filter.mp hp).2
  exact ((largePrimeContent hP h7 hn hB).mpr H) s k hk

theorem GdivEval {n : ℕ} (hn : 1≤n) (s : Bool) (R S : ℤ) :
    (G5 n:ℤ)∣homogeneous n (coeff n s) R S := by
  unfold homogeneous
  apply Finset.dvd_sum
  intro k hk
  have H := GdivCoeff (k:=k) hn (by have := mem_range.mp hk;omega) s
  have H' : (G5 n:ℤ)∣(coeff n s k:ℤ) := by exact_mod_cast H
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left H' _) _

theorem Gcoprime {n p : ℕ} (hp : p.Prime) (hp7 : p<7) : Nat.Coprime p (G5 n) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  obtain ⟨q,hq,h⟩ := (hp.prime.dvd_finset_prod_iff (fun q : ℕ => q)).mp h
  have H := (mem_filter.mp hq).2
  have E := (Nat.prime_dvd_prime_iff_eq hp H.1).mp h
  omega

theorem combinedStrip5 {n : ℕ} (hn : 1≤n) (s : Bool) {R S : ℤ} (hR : (5:ℤ)∣R) :
    ((5:ℤ)^n*(G5 n:ℤ))∣homogeneous n (coeff n s) R S := by
  have H : IsCoprime (5:ℤ) (G5 n:ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using Gcoprime (n:=n) prime5 (by decide)
  exact H.pow_left.mul_dvd (strip5 s hR) (GdivEval hn s R S)

theorem combinedStrip25 {n : ℕ} (hn : 1≤n) (s : Bool) {R S : ℤ} (hR : (5:ℤ)^2∣R) :
    ((D5 n:ℤ)*(G5 n:ℤ))∣homogeneous n (coeff n s) R S := by
  have H : IsCoprime (5:ℤ) (G5 n:ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using Gcoprime (n:=n) prime5 (by decide)
  unfold D5
  push_cast
  have J : (5:ℤ)^(n+padicValNat 5 (n.factorial))∣homogeneous n (coeff n s) R S := by simpa [D5] using (strip25 (n:=n) (S:=S) s hR)
  exact H.pow_left.mul_dvd J (GdivEval hn s R S)

end Quintic850.N39
#print axioms Quintic850.N39.GdivCoeff
#print axioms Quintic850.N39.combinedStrip5
#print axioms Quintic850.N39.combinedStrip25
