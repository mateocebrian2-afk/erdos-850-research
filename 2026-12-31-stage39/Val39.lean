import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic
namespace Quintic850.N39
open Finset Nat
set_option maxHeartbeats 800000

theorem notDvdFact {p m : ℕ} (hp : p.Prime) (h : m < p) : ¬ p ∣ m ! := by
  induction m with
  | zero => simpa [Nat.factorial_zero] using hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · have := Nat.le_of_dvd (by omega : 0 < m+1) hd
      omega
    · exact ih (by omega) hd

/-- Only the first Legendre term is present below p². -/
theorem factVal {p N : ℕ} (hp : p.Prime) (hN : N<p*p) :
    padicValNat p (N !) = N/p := by
  letI : Fact p.Prime := ⟨hp⟩
  have H : N/p<p := (Nat.div_lt_iff_lt_mul hp.pos).mpr hN
  rw [← padicValNat_mul_div_factorial, padicValNat_factorial_mul,
    padicValNat.eq_zero_of_not_dvd (notDvdFact hp H),zero_add]

/-- Exact first-level Kummer carry, with no restriction on the quotient n/p. -/
theorem chooseVal {p n k : ℕ} (hp : p.Prime) (hk : k≤n) (hn : 2*n<p*p) :
    padicValNat p ((2*n-k).choose n) =
      if p≤n%p+(n-k)%p then 1 else 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn' : n≤2*n-k := by omega
  have hne := Nat.choose_ne_zero hn'
  have E := congrArg (padicValNat p) (Nat.choose_mul_factorial_mul_factorial hn')
  rw [padicValNat.mul (mul_ne_zero hne (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul hne (Nat.factorial_ne_zero _),factVal hp (by omega : n<p*p),
    factVal hp (by omega : 2*n-k-n<p*p),factVal hp (by omega : 2*n-k<p*p),
    show 2*n-k-n=n-k by omega,show 2*n-k=n+(n-k) by omega,Nat.add_div hp.pos] at E
  rw [show n+(n-k)=2*n-k by omega] at E
  omega

theorem valSmall {p x : ℕ} (hp : p.Prime) (hx : 0<x) (hB : x<p*p) :
    padicValNat p x = if p∣x then 1 else 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hd : p∣x
  · rw [if_pos hd]
    have H := one_le_padicValNat_of_dvd hx.ne' hd
    have H' : ¬2≤padicValNat p x := by
      intro hq
      have hh := (padicValNat_dvd_iff_le hx.ne').mpr hq
      have hh' := Nat.le_of_dvd hx hh
      rw [pow_two] at hh'
      omega
    omega
  · rw [if_neg hd,padicValNat.eq_zero_of_not_dvd hd]

theorem valProd {p k : ℕ} (hp : p.Prime) (f : ℕ → ℕ)
    (hf : ∀ i<k, f i≠0) :
    padicValNat p (∏ i ∈ range k, f i) = ∑ i ∈ range k, padicValNat p (f i) := by
  letI : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,sum_range_succ,padicValNat.mul
      (Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (by have := mem_range.mp hi;omega)))
      (hf k (by omega)),ih (fun i hi => hf i (by omega))]

/-- Exact first-level valuation in an arithmetic progression below p².
    The input t is its unique residue-class index, not a prime interval ansatz. -/
theorem progressionVal {p m A k t : ℕ} (hp : p.Prime) (hm : 0<m)
    (hcop : Nat.Coprime p m) (hA : ∀ i<k, m*i<A) (hB : A<p*p) (ht : t<p)
    (hcong : m*t ≡ A [MOD p]) :
    padicValNat p (∏ i ∈ range k, (A-m*i)) =
      k/p + if t<k%p then 1 else 0 := by
  have hlt := hA
  rw [valProd hp _ (fun i hi => Nat.sub_ne_zero_of_lt (hlt i hi))]
  have E : (∑ i ∈ range k, padicValNat p (A-m*i)) =
      ∑ i ∈ range k, if i ≡ t [MOD p] then (1:ℕ) else 0 := by
    apply sum_congr rfl
    intro i hi
    have hmi := hlt i (mem_range.mp hi)
    have hdiv : p∣A-m*i ↔ i ≡ t [MOD p] := by
      rw [← Nat.modEq_iff_dvd' hmi.le]
      constructor
      · intro H
        exact Nat.ModEq.cancel_left_of_coprime hcop (H.trans hcong.symm)
      · intro H
        exact (H.mul_left m).trans hcong
    rw [valSmall hp (Nat.sub_pos_of_lt hmi) (lt_of_le_of_lt (Nat.sub_le ..) hB)]
    simp only [hdiv]
  rw [E,Finset.sum_boole,←Nat.count_eq_card_filter_range,Nat.count_modEq_card k hp.pos t,
    Nat.mod_eq_of_lt ht]
  rfl
end Quintic850.N39
#print axioms Quintic850.N39.factVal
#print axioms Quintic850.N39.chooseVal
#print axioms Quintic850.N39.progressionVal
