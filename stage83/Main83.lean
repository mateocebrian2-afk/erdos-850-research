import Reach83
import Full83

namespace Stage83
open Cubic850
set_option maxHeartbeats 2200000

/-- All projections occur in the corresponding finite searches. -/
theorem rowsSound83 {A D R U : ℕ} (B : Bad83 A D R U) :
    (⟨D,R,U⟩ : Row83) ∈ rows83 A := by
  have h0 : project83 6 D R U ∈ seed83 := by
    exact List.mem_map.mpr ⟨U%6,List.mem_range.mpr (Nat.mod_lt _ (by decide)),by simp [project83,Nat.mod_one]⟩
  have h1 := stepSound83 B (M:=6) (f:=6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h0
  have h2 := stepSound83 B (M:=36) (f:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h1
  have h3 := stepSound83 B (M:=180) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h2
  have h4 := stepSound83 B (M:=360) (f:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h3
  have h5 := stepSound83 B (M:=2520) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h4
  have h6 := stepSound83 B (M:=5040) (f:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h5
  have h7 := stepSound83 B (M:=15120) (f:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h6
  have h8 := stepSound83 B (M:=166320) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h7
  have h9 := stepSound83 B (M:=332640) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h8
  have ht : project83 665280 D R U ∈ rows83 A := h9
  rw [project83,Nat.mod_eq_of_lt B.hd,Nat.mod_eq_of_lt B.hr,Nat.mod_eq_of_lt B.hu] at ht
  exact ht

/-- The only two computations required to establish the finite check. -/
theorem viaEmpty83 (e1 : empty83 1 = true) (e5 : empty83 5 = true) : Check83 665280 := by
  intro A D R U ha hd hr hu ho hd3 he hu3 hf
  by_contra hb
  have hrow := rowsSound83 (A:=A) (D:=D) (R:=R) (U:=U)
    ⟨hd,hr,hu,ho,hd3,he,hu3,hb,hf⟩
  have hnil : rows83 A = [] := by
    apply List.isEmpty_iff.mp
    rcases ha with rfl|rfl
    · exact e1
    · exact e5
  rw [hnil] at hrow
  exact List.not_mem_nil hrow

/-- The implication is independent of the method of evaluating the two lists. -/
theorem noCubicOfCheck83 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850) (hs : Check83 665280) : False :=
  noSixFull83 h (applyCheck83 h (by decide) (by decide) (by decide) hs)

end Stage83
#print axioms Stage83.rowsSound83
#print axioms Stage83.viaEmpty83
#print axioms Stage83.noCubicOfCheck83
