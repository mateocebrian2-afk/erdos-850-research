import Std
namespace Stage46

theorem noCommon (k a B : Nat) (hc : Nat.gcd a B=1) (hk : 1<k)
    (ha : k∣a) (hb : k∣B) : False := by
  have hd := Nat.dvd_gcd ha hb
  rw [hc] at hd
  have he := Nat.dvd_one.mp hd
  omega

theorem aMin11 (a B : Nat) (ha : 5≤a) (hc : Nat.gcd a B=1)
    (hB : 5040∣B) : 11≤a := by
  by_cases h : 11≤a
  · exact h
  exfalso
  have hs : a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  have hD : a∣5040 := by rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact noCommon a a B hc (by omega) (Nat.dvd_refl _) (Nat.dvd_trans hD hB)

theorem aEither (a B : Nat) (ha : 5≤a) (hc : Nat.gcd a B=1)
    (hB : 65520∣B) : a=11 ∨ 17≤a := by
  have h11 := aMin11 a B ha hc (Nat.dvd_trans (by decide : 5040∣65520) hB)
  by_cases h : a=11 ∨ 17≤a
  · exact h
  exfalso
  have hs : a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 := by omega
  have hD : a∣65520 := by rcases hs with rfl|rfl|rfl|rfl|rfl <;> decide
  exact noCommon a a B hc (by omega) (Nat.dvd_refl _) (Nat.dvd_trans hD hB)

theorem aMin17 (a B : Nat) (ha : 5≤a) (hc : Nat.gcd a B=1)
    (hB : 720720∣B) : 17≤a := by
  rcases aEither a B ha hc (Nat.dvd_trans (by decide : 65520∣720720) hB) with h|h
  · subst a
    exact False.elim (noCommon 11 11 B hc (by decide) (Nat.dvd_refl _) (Nat.dvd_trans (by decide : 11∣720720) hB))
  · exact h

/-- Finite modular power evaluation, same recurrence as Sieve44. -/
def mpow (l x n : Nat) : Nat :=
  if n=0 then 1%l else
    let r := mpow l x (n/2)
    if n%2=0 then (r*r)%l else ((r*r)%l*(x%l))%l
termination_by n
decreasing_by omega
set_option maxHeartbeats 0 in
theorem odd16 : (List.range 64).all (fun r => r%2==0 || mpow 64 r 16==1) = true := by native_decide
set_option maxHeartbeats 0 in
theorem period3 : mpow 131072 3 32768=1 ∧ mpow 131072 3 16384=65537 := by native_decide

def logarithms (u : Nat) : List Nat :=
  (List.range 32768).filter (fun E => (mpow 131072 3 E * mpow 131072 2049 u)%131072 == 1)
set_option maxHeartbeats 0 in
theorem log5 : logarithms 5=[11776] := by native_decide
set_option maxHeartbeats 0 in
theorem log7 : logarithms 7=[23040] := by native_decide

/-- A proof by expansion, used to transport a congruence to any power. -/
theorem powerDiff (x y m K : Int) (n : Nat) (hx : x=y+m*K) :
    ∃ V : Int, x^n=y^n+m*V := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨V,hV⟩ := ih
    refine ⟨V*x+y^n*K,?_⟩
    rw [Int.pow_succ,hV,Int.pow_succ]
    grind

/-- The a=11 case, from p^b≡1 (mod 64) and c≥17. -/
theorem dyadicConnection (U Y C L H : Int) (u : Nat)
    (hU : U=1+64*L) (hY : Y=131072*H)
    (h : C*(1+2048*U)^u=1+Y) :
    ∃ V : Int, C*2049^u=1+131072*V := by
  have hx : 1+2048*U=2049+131072*L := by grind
  obtain ⟨K,hK⟩ := powerDiff (1+2048*U) 2049 131072 L u hx
  rw [hK] at h
  exact ⟨H-C*K, by grind⟩
theorem aThree (a B : Nat) (ha : 5≤a) (hc : Nat.gcd a B=1)
    (hB : 5040∣B) : a=11 ∨ a=13 ∨ 17≤a := by
  have h11 := aMin11 a B ha hc hB
  by_cases h : a=11 ∨ a=13 ∨ 17≤a
  · exact h
  exfalso
  have hs : a=12 ∨ a=14 ∨ a=15 ∨ a=16 := by omega
  have hD : a∣5040 := by rcases hs with rfl|rfl|rfl|rfl <;> decide
  exact noCommon a a B hc (by omega) (Nat.dvd_refl _) (Nat.dvd_trans hD hB)

def logarithms13 (u : Nat) : List Nat :=
  (List.range 131072).filter (fun E => (mpow 524288 3 E * mpow 524288 8193 u)%524288 == 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem log13_5 : logarithms13 5=[47104] := by native_decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem log13_7 : logarithms13 7=[92160] := by native_decide
set_option maxHeartbeats 0 in
theorem period13 : mpow 524288 3 131072=1 ∧ mpow 524288 3 65536=262145 := by native_decide

theorem dyadicConnection13 (U Y C L H : Int) (u : Nat)
    (hU : U=1+64*L) (hY : Y=524288*H)
    (h : C*(1+8192*U)^u=1+Y) :
    ∃ V : Int, C*8193^u=1+524288*V := by
  have hx : 1+8192*U=8193+524288*L := by grind
  obtain ⟨K,hK⟩ := powerDiff (1+8192*U) 8193 524288 L u hx
  rw [hK] at h
  exact ⟨H-C*K, by grind⟩

/-- Once the two small-a cases have been excluded, previous 2-adic
    divisibility forces the next period for E. -/
theorem highA (a B E : Nat) (ha : 5≤a) (hc : Nat.gcd a B=1)
    (hB : 5040∣B) (h11 : a≠11) (h13 : a≠13)
    (hE : 2^(a-2)∣E) : 17≤a ∧ 32768∣E := by
  have h17 : 17≤a := by rcases aThree a B ha hc hB with h|h|h <;> omega
  have he : a-2=15+(a-17) := by omega
  rw [he, Nat.pow_add] at hE
  exact ⟨h17, Nat.dvd_trans (show 32768∣2^15*2^(a-17) from Nat.dvd_mul_right _ _) hE⟩

end Stage46
#print axioms Stage46.aMin11
#print axioms Stage46.aEither
#print axioms Stage46.aMin17
#print axioms Stage46.odd16
#print axioms Stage46.period3
#print axioms Stage46.log5
#print axioms Stage46.log7
#print axioms Stage46.powerDiff
#print axioms Stage46.dyadicConnection

#print axioms Stage46.aThree
#print axioms Stage46.log13_5
#print axioms Stage46.log13_7
#print axioms Stage46.period13
#print axioms Stage46.dyadicConnection13

#print axioms Stage46.highA
