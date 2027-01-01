import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A small prime power that distinguishes all elements of an arbitrary finite set. -/
namespace Stage98
set_option maxHeartbeats 1500000

def primePower98 (k : ℕ) : Prop := ∃ p a : ℕ, p.Prime ∧ 0<a ∧ k=p^a

def separate98 (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD k] → a=b

private theorem central {n : ℕ} : 2^n ≤ Nat.centralBinom n := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [Nat.succ_mul_centralBinom_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_left (n+1) ih]

theorem missingPower98 {d n : ℕ} (hd : 0<d) (hn : 0<n) (h : d<2^n) :
    ∃ k : ℕ, primePower98 k ∧ k≤2*n ∧ ¬k∣d := by
  by_contra! hno
  have hh : Nat.centralBinom n ∣ d := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.centralBinom_pos n).ne' hd.ne').mp
    intro p hp
    by_cases hz : (Nat.centralBinom n).factorization p=0
    · omega
    apply (hp.pow_dvd_iff_le_factorization hd.ne').mp
    exact hno _ ⟨p,_,hp,by omega,rfl⟩ (Nat.pow_factorization_choose_le (by omega : 0<2*n))
  exact (not_lt_of_ge (central.trans (Nat.le_of_dvd hd hh))) h

private def diff (a b : ℕ) := if a<b then b-a else 1

def differences98 (S : Finset ℕ) := ∏ a ∈ S, ∏ b ∈ S, diff a b

theorem differencesBound98 {S : Finset ℕ} {Y : ℕ} (hy : 0<Y)
    (hs : ∀ a∈S, a≤Y) :
    0<differences98 S ∧ differences98 S≤Y^(S.card^2) := by
  constructor
  · apply Finset.prod_pos
    intro a _
    apply Finset.prod_pos
    intro b _
    unfold diff
    split <;> omega
  · have hh (a : ℕ) : (∏ b∈S, diff a b) ≤ ∏ _b∈S, Y := by
      apply Finset.prod_le_prod (by intros; omega)
      intro b hb
      have := hs b hb
      unfold diff
      split <;> omega
    apply le_trans (Finset.prod_le_prod (s:=S) (f:=fun a => ∏ b∈S, diff a b) (by intros; omega) (fun a _ => hh a))
    simp only [Finset.prod_const,←pow_mul,pow_two]
    exact le_rfl

theorem separateOfMissing98 {S : Finset ℕ} {k : ℕ} (hh : ¬k∣differences98 S) :
    separate98 S k := by
  have h {a b : ℕ} (ha : a∈S) (hb : b∈S) (hlt : a<b) (he : a ≡ b [MOD k]) : False := by
    apply hh
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun i => ∏ j∈S, diff i j) ha)
    apply dvd_trans _ (Finset.dvd_prod_of_mem (diff a) hb)
    rw [diff,if_pos hlt]
    exact (Nat.modEq_iff_dvd' hlt.le).mp he
  intro a ha b hb he
  rcases lt_trichotomy a b with hl|hl|hl
  · exact (h ha hb hl he).elim
  · exact hl
  exact (h hb ha hl he.symm).elim

theorem smallSeparator98 {S : Finset ℕ} {Y : ℕ} (hy : 0<Y)
    (hs : ∀ a∈S, a≤Y) :
    ∃ k, primePower98 k ∧ k≤2*((Nat.log 2 Y+1)*S.card^2+1) ∧ separate98 S k := by
  obtain ⟨hd,hb⟩ := differencesBound98 hy hs
  have hL : Y ≤ 2^(Nat.log 2 Y+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) Y).le
  have hh : differences98 S < 2^((Nat.log 2 Y+1)*S.card^2+1) := by
    rw [pow_succ,pow_mul]
    have := hb.trans (Nat.pow_le_pow_left hL (S.card^2))
    omega
  obtain ⟨k,hp,hk,hn⟩ := missingPower98 hd (by omega) hh
  exact ⟨k,hp,hk,separateOfMissing98 hn⟩

end Stage98
