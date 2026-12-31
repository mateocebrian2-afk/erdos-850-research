from pathlib import Path
for stage,N,M in [(33,10,20),(34,16,48)]:
 rv='rval r' if stage==33 else 'rval i r'
 cap='77/33400' if stage==33 else '77*cap i'
 floor='71.1039' if stage==33 else '71.10405'
 base='(valid_params i).2.2.2.2.1' if stage==33 else '(valid_base i).2.2.2.2'
 text=f'''import Quadrature35
import Cierre{stage}
namespace Cubic850.N32.Corners{stage}
open Finset
open Cubic850.N35
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def z0 (i : Fin {N}) (j : Fin 4) (T : ℚ) : ℚ := (T*xq j+15*(yq j-dq j/2))/(2*F i)
def zs (i : Fin {N}) (j : Fin 4) : ℚ := 15*(dq j/(meshes i))/(2*F i)
def w0 (i : Fin {N}) (j : Fin 4) (R T : ℚ) : ℚ := B*(yq j-dq j/2)-A R T*xq j
def ws (i : Fin {N}) (j : Fin 4) : ℚ := B*(dq j/(meshes i))
def eligible (i : Fin {N}) (j : Fin 4) (T : ℚ) : Prop :=
  |z0 i j T| ≤ 1 ∧ |z0 i j T+(meshes i:ℚ)*zs i j| ≤ 1
theorem all_eligible : ∀ (i : Fin {N}) (v : Fin 2) (j : Fin 4), eligible i j (tval i v) := by
  unfold eligible
  native_decide

theorem node_eq (i : Fin {N}) (j : Fin 4) (R T : ℚ) (k : ℕ) :
    qNode (offsetsI i) (slopesI i) (w0 i j R T) (ws i j) (z0 i j T) (zs i j) k =
      envelope i j (mesh i j k) R T := by
  have hw : w0 i j R T+(k:ℚ)*ws i j = B*(yq j+mesh i j k)-A R T*xq j := by
    unfold w0 ws mesh
    ring
  have hz : z0 i j T+(k:ℚ)*zs i j = (T*xq j+15*(yq j+mesh i j k))/(2*F i) := by
    unfold z0 zs mesh
    ring
  unfold qNode
  rw [hw,hz]
  rfl

theorem qTrap_eq (i : Fin {N}) (j : Fin 4) (R T : ℚ) :
    qTrap (offsetsI i) (slopesI i) (w0 i j R T) (ws i j) (z0 i j T) (zs i j)
        (dq j/(meshes i)) (meshes i) = trap i j R T := by
  unfold qTrap trap
  simp_rw [node_eq]
  have hp := {base}
  have H := N32.Slabs.trap_sum_identity (fun k => envelope i j (mesh i j k) R T) (meshes i-1)
  have he : meshes i-1+1=meshes i := by omega
  rw [he] at H
  rw [H]

def rapidTrap (i : Fin {N}) (j : Fin 4) (R T : ℚ) : ℚ :=
  boundTrap (offsetsI i) (slopesI i) (w0 i j R T) (ws i j) (z0 i j T) (zs i j)
    (dq j/(meshes i)) (meshes i)
theorem trap_rapid (i : Fin {N}) (j : Fin 4) (R T : ℚ) (h : eligible i j T) :
    trap i j R T ≤ rapidTrap i j R T := by
  rw [←qTrap_eq]
  unfold rapidTrap
  apply trap_bound _ _ _ _ _ _ _ _ {base}
  · apply div_nonneg
    · fin_cases j <;> norm_num [dq]
    · positivity
  · exact h.1
  · exact h.2

def rapidTotal (i : Fin {N}) (R T : ℚ) : ℚ :=
  10.0304*A R T+3*7.21075*B+fac i+par+{cap}+0.000041+tangent i-offset i+
    (∑ j,(rapidTrap i j R T+errY i j))+7*errT i
theorem total_rapid (i : Fin {N}) (r v : Fin 2) :
    total i ({rv}) (tval i v) ≤ rapidTotal i ({rv}) (tval i v) := by
  unfold total rapidTotal
  have H := sum_le_sum (s:=(univ : Finset (Fin 4))) (fun j _ =>
    add_le_add_right (trap_rapid i j ({rv}) (tval i v) (all_eligible i v j)) (errY i j))
  linarith only [H]

end Cubic850.N32.Corners{stage}
#print axioms Cubic850.N32.Corners{stage}.total_rapid
'''
 Path(f'Adapter{stage}35.lean').write_text(text)
