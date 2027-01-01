import FieldData84
import Mathlib.Data.Nat.Prime.Basic

namespace Stage84

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def bound84 (l : ℕ) :=
  if l < 9 then 3 else if l < 25 then 5 else if l < 256 then 16
  else if l < 4096 then 64 else if l < 65536 then 256 else 580

private def trial84 (l : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (l%(n+2) != 0) && trial84 l n

private theorem tested84 {l n : ℕ} (ht : trial84 l n = true) :
    ∀ m : ℕ, 2≤m → m≤n+1 → ¬ m∣l := by
  induction n with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    rw [trial84, Bool.and_eq_true, bne_iff_ne] at ht
    intro m h1 h2
    rcases h2.eq_or_lt with rfl|hs
    · exact mt Nat.dvd_iff_mod_eq_zero.mp ht.1
    · exact ih ht.2 m h1 (by omega)

/-- Kernel check of all field characteristics and their exponent periods. -/
theorem dataValid84 {M l g : ℕ}
    (hm : M ∈ [36,180,360,2520,5040,15120,166320,332640,665280,1330560])
    (hl : (l,g) ∈ data84 M) :
    l.Prime ∧ 5≤l ∧ l≤500000 ∧ l-1 ∣ M := by
  have hall : ([36,180,360,2520,5040,15120,166320,332640,665280,1330560] : List ℕ).all
      (fun m => (data84 m).all (fun x =>
        decide ((2≤x.1 ∧ x.1 < (bound84 x.1)^2 ∧ trial84 x.1 (bound84 x.1) = true) ∧ 5≤x.1 ∧ x.1≤500000 ∧ x.1-1 ∣ m))) = true := by
    decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall M hm) (l,g) hl)
  have hb : Nat.sqrt l < bound84 l := Nat.sqrt_lt.mpr (by rw [←pow_two]; exact h.1.2.1)
  exact ⟨Nat.prime_def_le_sqrt.mpr ⟨h.1.1,
    fun m h₂ hs => tested84 h.1.2.2 m h₂ (hs.trans (Nat.le_succ_of_le hb.le))⟩, h.2⟩

end Stage84

#print axioms Stage84.dataValid84
