import Calc33
import Turbo32
namespace Cubic850.N32.Corners33
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def chebVec (z : ℚ) : Vector ℚ 20 :=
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
  let t11 := 2*z*t10-t9
  let t12 := 2*z*t11-t10
  let t13 := 2*z*t12-t11
  let t14 := 2*z*t13-t12
  let t15 := 2*z*t14-t13
  let t16 := 2*z*t15-t14
  let t17 := 2*z*t16-t15
  let t18 := 2*z*t17-t16
  let t19 := 2*z*t18-t17
  let t20 := 2*z*t19-t18
  #v[t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]

theorem chebVec_eq (z : ℚ) (d : Fin 20) :
    (chebVec z)[d.val] = Momentos26.Cert11.chebQ (d.val+1) z := by
  fin_cases d <;> rfl
def turboEnv (i : Fin 10) (j : Fin 4) (y R T : ℚ) : ℚ :=
  let v := chebVec ((T*xq j+15*(yq j+y))/(2*F i))
  let w := B*(yq j+y)-A R T*xq j
  (List.finRange 7).foldr (fun k a => max (hq k*w+s i k+∑ d : Fin 20,lam i k d*v[d.val]) a) 0
theorem turboEnv_eq (i : Fin 10) (j : Fin 4) (y R T : ℚ) :
    turboEnv i j y R T = envelope i j y R T := by
  unfold turboEnv envelope score
  simp only [chebVec_eq]
def turboTrap (i : Fin 10) (j : Fin 4) (R T : ℚ) : ℚ :=
  dq j/(meshes i)*((turboEnv i j (mesh i j 0) R T+turboEnv i j (mesh i j (meshes i)) R T)/2+
    ∑ k ∈ range (meshes i-1),turboEnv i j (mesh i j (k+1)) R T)
theorem turboTrap_eq (i : Fin 10) (j : Fin 4) (R T : ℚ) : turboTrap i j R T = trap i j R T := by
  unfold turboTrap trap
  simp only [turboEnv_eq]
  have hp := (valid_params i).2.2.2.2.1
  have H := N32.Slabs.trap_sum_identity (fun k => envelope i j (mesh i j k) R T) (meshes i-1)
  have he : meshes i-1+1=meshes i := by omega
  rw [he] at H
  rw [H]
def turboTotal (i : Fin 10) (R T : ℚ) : ℚ :=
  10.0304*A R T+3*7.21075*B+fac i+par+77/33400+0.000041+tangent i-offset i+
    (∑ j,(turboTrap i j R T+errY i j))+7*errT i
theorem turboTotal_eq (i : Fin 10) (R T : ℚ) : turboTotal i R T=total i R T := by
  unfold turboTotal total
  simp only [turboTrap_eq]
end Cubic850.N32.Corners33
