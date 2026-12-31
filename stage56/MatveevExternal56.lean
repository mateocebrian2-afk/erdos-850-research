import PrimeLogs56
namespace Stage56
set_option maxHeartbeats 0

/-- External Matveev (2000), Theorem 2.1, for three positive integer
    logarithms over Q, using the weighted parameter. Stated explicitly
    as a Proposition to be supplied from that published theorem.
    We deliberately do not introduce an axiom or prove Matveev's theorem. -/
def MatveevQThree56 : Prop :=
  ∀ (n1 n2 n3 : Nat) (x y z : Int) (B : Nat),
    1<n1 → 1<n2 → 1<n3 → z≠0 → 1≤B →
    (∀ i j k : Int, (i:ℝ)*Real.log n1+(j:ℝ)*Real.log n2+(k:ℝ)*Real.log n3=0 →
      i=0 ∧ j=0 ∧ k=0) →
    |(x:ℝ)| * Real.log n1≤(B:ℝ)*Real.log n3 →
    |(y:ℝ)| * Real.log n2≤(B:ℝ)*Real.log n3 →
    |(z:ℝ)| * Real.log n3≤(B:ℝ)*Real.log n3 →
    let L := (x:ℝ)*Real.log n1+(y:ℝ)*Real.log n2+(z:ℝ)*Real.log n3;
    -(matveevC56*matveevC056*Real.log (3*Real.exp 1/2*(B:ℝ))*
      Real.log n1*Real.log n2*Real.log n3)<Real.log (abs L)

/-- All number-theoretic hypotheses for the specialized bound are now
    explicit and proved, including integer-linear independence. -/
theorem specializeMatveev56 (h : MatveevQThree56) : WeightedMatveevThree56 := by
  intro p e T M B hp hp3 hM hB he ht hm
  dsimp only
  intro hL
  have H := h 2 3 p (e:Int) (-(T:Int)) (-(M:Int)) B (by decide) (by decide)
    (by omega) (by omega) hB
    (by simpa using primeLogsIndependent56 p hp hp3)
    (by simpa using he) (by simpa using ht) (by simpa using hm)
  simp only [Int.cast_natCast,Int.cast_neg,Nat.cast_ofNat] at H
  have heq : (e:ℝ)*Real.log 2+ -(T:ℝ)*Real.log 3+ -(M:ℝ)*Real.log p =
      (e:ℝ)*Real.log 2-(T:ℝ)*Real.log 3-(M:ℝ)*Real.log p := by ring
  rw [heq,abs_of_pos hL] at H
  convert H using 1
  unfold matveevK56
  ring
end Stage56
#print axioms Stage56.specializeMatveev56
