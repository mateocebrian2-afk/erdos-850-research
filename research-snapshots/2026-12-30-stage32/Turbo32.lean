import FastSlab32
namespace Cubic850.N32.Slabs
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def chebVec (z : ℚ) : Vector ℚ 10 :=
  let t1 := z
  let t2 := 2*z*t1-1
  let t3 := 2*z*t2-t1
  let t4 := 2*z*t3-t2
  let t5 := 2*z*t4-t3
  let t6 := 2*z*t5-t4
  let t7 := 2*z*t6-t5
  let t8 := 2*z*t7-t6
  let t9 := 2*z*t8-t7
  let t10 := 2*z*t9-t8
  #v[t1,t2,t3,t4,t5,t6,t7,t8,t9,t10]

theorem chebVec_eq (z : ℚ) (d : Fin 10) :
    (chebVec z)[d.val] = Momentos26.Cert11.chebQ (d.val+1) z := by
  fin_cases d <;> rfl

def turboEndpoint (i : Fin 26) (j : Fin 4) (y T : ℚ) : ℚ :=
  let v := chebVec ((T*xq j+15*(yq j+y))/(2*F i))
  let w := B*(yq j+y)-A i*xq j
  (List.finRange 7).foldr (fun k a => max (hq k*w+s i k+∑ d : Fin 10,lam i k d*v[d.val]) a) 0

theorem turboEndpoint_eq (i : Fin 26) (j : Fin 4) (y T : ℚ) :
    turboEndpoint i j y T = fastEndpoint i j y T := by
  unfold turboEndpoint fastEndpoint
  simp only [chebVec_eq,Vector.getElem_ofFn]

def turboEnv (i : Fin 26) (j : Fin 4) (y : ℚ) : ℚ :=
  max (turboEndpoint i j y (low i)) (turboEndpoint i j y (high i))
theorem turboEnv_eq (i : Fin 26) (j : Fin 4) (y : ℚ) :
    turboEnv i j y = envelope i j y := by unfold turboEnv;rw [turboEndpoint_eq,turboEndpoint_eq,←fastEnv_eq];rfl

theorem trap_sum_identity (f : ℕ → ℚ) (M : ℕ) :
    (∑ k ∈ range (M+1),(f k+f (k+1))/2) =
      (f 0+f (M+1))/2+(∑ k ∈ range M,f (k+1)) := by
  induction M with
  | zero => simp
  | succ m ih => rw [sum_range_succ,sum_range_succ (f:=fun k => f (k+1)),ih];ring

def turboTrap (i : Fin 26) (j : Fin 4) : ℚ :=
  dq j/512*((turboEnv i j (mesh j 0)+turboEnv i j (mesh j 512))/2+
    ∑ k ∈ range 511,turboEnv i j (mesh j (k+1)))
theorem turboTrap_eq (i : Fin 26) (j : Fin 4) : turboTrap i j = trap i j := by
  unfold turboTrap trap
  simp only [turboEnv_eq]
  rw [show (512:ℕ)=511+1 by decide,trap_sum_identity]

def turboTotal (i : Fin 26) : ℚ :=
  10.0304*A i+3*7.21127*B+fac i+par+119/33400+0.00004+tangent i-offset i+
    (∑ j,(turboTrap i j+errY i j))+7*errT i
theorem turboTotal_eq (i : Fin 26) : turboTotal i=total i := by
  unfold turboTotal total
  simp only [turboTrap_eq]
end Cubic850.N32.Slabs
