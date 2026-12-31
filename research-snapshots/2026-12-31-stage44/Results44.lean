import Correct44

namespace Erdos850.N44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kill5 : sieve 20790 29 5 plan = false := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kill7 : sieve 20790 17 7 plan = false := by native_decide

/-- These are new entire projective class exclusions, not exclusions
    of only the representative pairs. -/
theorem exclude5 {p q a b c d t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpBig : 100000000≤p) (hqBig : 100000000≤q)
    (htu : 5≤t) (hab : a.Coprime b) (hcd : c.Coprime d)
    (he8 : 8∣t-5) (heU : (t-5).Coprime 5)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^5) :
    ¬ b*29 ≡ d*20790 [MOD baseM] := by
  intro hs
  have h := sieveCorrect hp hq hpBig hqBig htu hab hcd he8 heU
    (by decide : Nat.Coprime 20790 29) H1 H2 hs
  rw [kill5] at h
  contradiction

theorem exclude7 {p q a b c d t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpBig : 100000000≤p) (hqBig : 100000000≤q)
    (htu : 7≤t) (hab : a.Coprime b) (hcd : c.Coprime d)
    (he8 : 8∣t-7) (heU : (t-7).Coprime 7)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^7) :
    ¬ b*17 ≡ d*20790 [MOD baseM] := by
  intro hs
  have h := sieveCorrect hp hq hpBig hqBig htu hab hcd he8 heU
    (by decide : Nat.Coprime 20790 17) H1 H2 hs
  rw [kill7] at h
  contradiction

/-- Check the reported witnesses in the weaker, earlier modulus,
    with the new independent local rules. -/
def oldCheck (R S u j e : ℕ) : Bool :=
    good R S u 60480 j e &&
    ((prepare R S u (plan.take 9)).flatMap Prod.snd).all (fun l => localOK l j e)

set_option maxHeartbeats 0 in
theorem old5 : oldCheck 20790 29 5 5269 20352 = true := by native_decide
set_option maxHeartbeats 0 in
theorem old7 : oldCheck 20790 17 7 23299 46848 = true := by native_decide

end Erdos850.N44
#print axioms Erdos850.N44.sieveCorrect
#print axioms Erdos850.N44.exclude5
#print axioms Erdos850.N44.exclude7
