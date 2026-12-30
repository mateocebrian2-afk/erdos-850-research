import SlabCalc32
namespace Cubic850.N32.Slabs
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Cache the ten Chebyshev values once per node (otherwise the rational
checker recomputes the same values fourteen times). -/
def fastEndpoint (i : Fin 26) (j : Fin 4) (y T : ℚ) : ℚ :=
  let v : Vector ℚ 10 := Vector.ofFn (fun d : Fin 10 =>
    Momentos26.Cert11.chebQ (d.val+1) ((T*xq j+15*(yq j+y))/(2*F i)))
  let w := B*(yq j+y)-A i*xq j
  (List.finRange 7).foldr (fun k a => max (hq k*w+s i k+∑ d : Fin 10,lam i k d*v[d.val]) a) 0

def fastEnv (i : Fin 26) (j : Fin 4) (y : ℚ) : ℚ :=
  max (fastEndpoint i j y (low i)) (fastEndpoint i j y (high i))

theorem fastEndpoint_eq (i : Fin 26) (j : Fin 4) (y T : ℚ) :
    fastEndpoint i j y T =
    (List.finRange 7).foldr (fun k a => max (score i k j y T) a) 0 := by
  unfold fastEndpoint score
  simp only [Vector.getElem_ofFn]

theorem fastEnv_eq (i : Fin 26) (j : Fin 4) (y : ℚ) :
    fastEnv i j y = envelope i j y := by
  unfold fastEnv envelope
  rw [fastEndpoint_eq,fastEndpoint_eq]
  generalize List.finRange 7 = l
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.foldr_cons]
    rw [←ih]
    ac_rfl

def fastTrap (i : Fin 26) (j : Fin 4) : ℚ :=
  dq j/512*(∑ k ∈ range 512,(fastEnv i j (mesh j k)+fastEnv i j (mesh j (k+1)))/2)
theorem fastTrap_eq (i : Fin 26) (j : Fin 4) : fastTrap i j = trap i j := by
  unfold fastTrap trap
  simp only [fastEnv_eq]

def fastTotal (i : Fin 26) : ℚ :=
  10.0304*A i+3*7.21127*B+fac i+par+119/33400+0.00004+tangent i-offset i+
    (∑ j,(fastTrap i j+errY i j))+7*errT i
theorem fastTotal_eq (i : Fin 26) : fastTotal i=total i := by
  unfold fastTotal total
  simp only [fastTrap_eq]
end Cubic850.N32.Slabs
