import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
namespace Stage65

/-- External published exhaustive computation, Dorais--Klyve 2011,
    section 4.1. Conservative bound below their exact search endpoint.
    This is explicitly a proposition, not a Lean axiom or a claim that
    their enormous search has been repeated. -/
def MirimanoffSearch65 : Prop :=
  ∀ p : Nat, p.Prime → 5≤p → p≤970000000000000 →
    p^2∣3^(p-1)-1 → p=11 ∨ p=1006003

theorem externalPLower65 (p : Nat) (hp : p.Prime) (hpmin : 100000000<p)
    (hval : p^5∣3^(p-1)-1) (hsearch : MirimanoffSearch65) :
    970000000000000<p := by
  by_contra! h
  have H := hsearch p hp (by omega) h ((pow_dvd_pow p (by decide : 2≤5)).trans hval)
  rcases H with H|H <;> omega

theorem externalQLower65 (p q b : Nat) (hp : p.Prime) (hpmin : 100000000<p)
    (hval : p^5∣3^(p-1)-1) (hb : 6≤b) (hq : p^b<q)
    (hsearch : MirimanoffSearch65) :
    (970000000000000:Nat)^6<q := by
  have H := externalPLower65 p hp hpmin hval hsearch
  exact ((Nat.pow_lt_pow_left H (by decide : 6≠0)).trans_le
    (Nat.pow_le_pow_right hp.pos hb)).trans hq

#print axioms Stage65.externalPLower65
#print axioms Stage65.externalQLower65
end Stage65
