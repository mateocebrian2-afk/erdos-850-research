import Calc34
import Fast33
import Mathlib.Data.List.Iterate
namespace Cubic850.N32.Corners34
open Finset
open Cubic850.N32.Corners33 (intPair intPair_cast)
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def commonCheb (z : ℚ) (d : Fin 48) : ℤ :=
  (intPair z.num z.den (d.val+1)).1 * (z.den:ℤ)^(47-d.val)

theorem commonCheb_cast (z : ℚ) (d : Fin 48) :
    (commonCheb z d:ℚ) = (z.den:ℚ)^48 * Momentos26.Cert11.chebQ (d.val+1) z := by
  unfold commonCheb Momentos26.Cert11.chebQ
  push_cast
  rw [(intPair_cast z (d.val+1)).1]
  have hd := d.isLt
  have he : d.val+1+(47-d.val)=48 := by omega
  calc
    (z.den:ℚ)^(d.val+1)*(Momentos26.Cert11.chebPair z (d.val+1)).1*(z.den:ℚ)^(47-d.val) =
        (z.den:ℚ)^(d.val+1)*(z.den:ℚ)^(47-d.val)*(Momentos26.Cert11.chebPair z (d.val+1)).1 := by ring
    _ = _ := by rw [←pow_add,he]


def intStep (a b : ℤ) (p : ℤ×ℤ) : ℤ×ℤ := (p.2,2*a*p.2-b*b*p.1)
theorem iterate_intPair (a b : ℤ) (n : ℕ) :
    (intStep a b)^[n] (1,a) = intPair a b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl

/-- Compute the recurrence once, storing all moments, rather than evaluating
each degree recursively. -/
def intVec (z : ℚ) : Vector ℤ 48 :=
  let pairs := (List.iterate (intStep z.num z.den) (1,z.num) 49).toArray
  Vector.ofFn (fun d => ((pairs[d.val+1]?).getD (0,0)).1*(z.den:ℤ)^(47-d.val))
theorem intVec_get (z : ℚ) (d : Fin 48) : (intVec z)[d.val]=commonCheb z d := by
  unfold intVec commonCheb
  rw [Vector.getElem_ofFn]
  simp only [List.getElem?_toArray]
  rw [List.getElem?_iterate _ _ _ _ (by have := d.isLt;omega),iterate_intPair]
  rfl
def intScore (i : Fin 16) (k : Fin 7) (w z : ℚ) (v : Vector ℤ 48) : ℚ :=
  hq k*w+s i k+ ((∑ d : Fin 48,slopesI i k d*v[d.val]):ℤ) / (100000*(z.den:ℚ)^48)

theorem intScore_eq (i : Fin 16) (k : Fin 7) (w z : ℚ) :
    intScore i k w z (intVec z) =
    hq k*w+s i k+∑ d : Fin 48,lam i k d*Momentos26.Cert11.chebQ (d.val+1) z := by
  unfold intScore
  congr 1
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro d _
  rw [intVec_get]
  rw [commonCheb_cast]
  unfold lam
  have hd : (z.den:ℚ) ≠ 0 := by exact_mod_cast z.den_nz
  field_simp

def intEnv (i : Fin 16) (j : Fin 4) (y R T : ℚ) : ℚ :=
  let z := (T*xq j+15*(yq j+y))/(2*F i)
  let w := B*(yq j+y)-A R T*xq j
  let v := intVec z
  (List.finRange 7).foldr (fun k a => max (intScore i k w z v) a) 0

theorem intEnv_eq (i : Fin 16) (j : Fin 4) (y R T : ℚ) :
    intEnv i j y R T=envelope i j y R T := by
  unfold intEnv envelope score
  simp only [intScore_eq]

-- Round only upwards, so each exact rational value is dominated.
def ceilEnv (i : Fin 16) (j : Fin 4) (y R T : ℚ) : ℤ := ⌈100000000*intEnv i j y R T⌉
theorem ceilEnv_le (i : Fin 16) (j : Fin 4) (y R T : ℚ) :
    envelope i j y R T ≤ (ceilEnv i j y R T:ℚ)/100000000 := by
  unfold ceilEnv
  rw [←intEnv_eq]
  apply (le_div_iff₀ (by norm_num : (0:ℚ)<100000000)).mpr
  rw [mul_comm]
  exact Int.le_ceil _

def fastTrap (i : Fin 16) (j : Fin 4) (R T : ℚ) : ℚ :=
  dq j/(meshes i)*((ceilEnv i j (mesh i j 0) R T+ceilEnv i j (mesh i j (meshes i)) R T+
    2*(∑ k ∈ range (meshes i-1),ceilEnv i j (mesh i j (k+1)) R T):ℤ):ℚ)/200000000


def endpointTrap (i : Fin 16) (j : Fin 4) (R T : ℚ) : ℚ :=
  dq j/(meshes i)*((envelope i j (mesh i j 0) R T+envelope i j (mesh i j (meshes i)) R T)/2+
    ∑ k ∈ range (meshes i-1),envelope i j (mesh i j (k+1)) R T)
theorem endpointTrap_eq (i : Fin 16) (j : Fin 4) (R T : ℚ) : endpointTrap i j R T=trap i j R T := by
  unfold endpointTrap trap
  have hp := (valid_base i).2.2.2.2
  have H := N32.Slabs.trap_sum_identity (fun k => envelope i j (mesh i j k) R T) (meshes i-1)
  have he : meshes i-1+1=meshes i := by omega
  rw [he] at H
  rw [H]
theorem endpointTrap_le (i : Fin 16) (j : Fin 4) (R T : ℚ) :
    endpointTrap i j R T ≤ fastTrap i j R T := by
  have h0 := ceilEnv_le i j (mesh i j 0) R T
  have h1 := ceilEnv_le i j (mesh i j (meshes i)) R T
  have H := sum_le_sum (s:=range (meshes i-1)) (fun k _ => ceilEnv_le i j (mesh i j (k+1)) R T)
  rw [←sum_div] at H
  unfold endpointTrap fastTrap
  push_cast
  have hq : 0 ≤ dq j/(meshes i) := by
    apply div_nonneg
    · fin_cases j <;> norm_num [dq]
    · positivity
  have hE := mul_le_mul_of_nonneg_left (show
      (envelope i j (mesh i j 0) R T + envelope i j (mesh i j (meshes i)) R T)/2+
          (∑ k ∈ range (meshes i-1),envelope i j (mesh i j (k+1)) R T) ≤
      ((ceilEnv i j (mesh i j 0) R T:ℚ)+(ceilEnv i j (mesh i j (meshes i)) R T:ℚ)+
        2*(∑ k ∈ range (meshes i-1),(ceilEnv i j (mesh i j (k+1)) R T:ℚ)))/200000000 by
      linarith only [h0,h1,H]) hq
  linear_combination hE

def fastTotal (i : Fin 16) (R T : ℚ) : ℚ :=
  10.0304*A R T+3*7.21075*B+fac i+par+77*cap i+0.000041+tangent i-offset i+
    (∑ j,(fastTrap i j R T+errY i j))+7*errT i
theorem total_le (i : Fin 16) (R T : ℚ) : total i R T ≤ fastTotal i R T := by
  unfold total fastTotal
  have H := sum_le_sum (s:=(univ : Finset (Fin 4))) (fun j _ =>
    add_le_add_right ((endpointTrap_eq i j R T).symm.le.trans (endpointTrap_le i j R T)) (errY i j))
  linarith only [H]

end Cubic850.N32.Corners34
#print axioms Cubic850.N32.Corners34.total_le
