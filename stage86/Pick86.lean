import Interp86
import Minor86

namespace Stage86
open Finset MvPolynomial Stage85
set_option maxHeartbeats 1500000
variable {p d M E T h K I V W : ℕ}

/-- Re-select the minor after translation. The block choices do not
    need the same column enumeration. -/
theorem pick86 (H : Narrow85 p d M E T)
    (P : Params86 p d M E T h K I V W) (hh : h=⌈Real.log d⌉₊)
    (hv : V=100000*h^2) (hn : ¬Short86 M E T h) (k : Fin W) :
    ∃ r s v : Row86 K → ℕ,
      (∀ j, r j<2*I) ∧ (∀ j, s j<2*I) ∧
      (∀ j, 2*V*k.val ≤ v j) ∧ (∀ j, v j < 2*V*(k.val+1)) ∧
      (Matrix.of fun i j : Row86 K =>
        ((M*r j+E*v j).choose i.r : ZMod p) *
        ((M*s j+T*v j).choose i.s : ZMod p)).det ≠ 0 := by
  letI : Fact p.Prime := ⟨H.hp⟩
  let r := fun t : Grid86 I V × Grid86 I V => t.1.1.val+t.2.1.val
  let s := fun t : Grid86 I V × Grid86 I V => t.1.2.1.val+t.2.2.1.val
  let v := fun t : Grid86 I V × Grid86 I V => t.1.2.2.val+t.2.2.2.val+2*V*k.val
  let x := fun t => M*r t+E*v t
  let y := fun t => M*s t+T*v t
  let z : Fin 2 → ZMod p := ![↑(E*(2*V*k.val)),↑(T*(2*V*k.val))]
  have he (f : MvPolynomial (Fin 2) (ZMod p)) (hd : f.totalDegree < K)
      (hf : ∀ t, eval ![(x t : ZMod p), (y t : ZMod p)] f=0) : f=0 := by
    have hu : shift86 z f = 0 := by
      apply interpolate86 H P hh hv hn _ ((degreeShift86 _ _).trans_lt hd)
      intro a b
      rw [evalShift86]
      have he : point86 p M E T a + point86 p M E T b + z =
          ![(x (a,b) : ZMod p), (y (a,b) : ZMod p)] := by
        ext i
        fin_cases i <;> simp [point86,z,x,y,r,s,v] <;> ring
      rw [he]
      exact hf _
    rw [←cancelShift86 z f,hu,map_zero]
  obtain ⟨e,_,hB⟩ := minor86 H.hp P.kmin P.kmax x y he
  refine ⟨r ∘ e,s ∘ e,v ∘ e,?_,?_,?_,?_,hB⟩
  · intro j; dsimp [r]; omega
  · intro j; dsimp [s]; omega
  · intro j; dsimp [v]; omega
  · intro j; dsimp [v]; rw [Nat.mul_add,Nat.mul_one]; omega

end Stage86
#print axioms Stage86.pick86
