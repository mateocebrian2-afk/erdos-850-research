import Turbo33
namespace Cubic850.N32.Corners33
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def intPair (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,a)
  | n+1 => let p := intPair a b n; (p.2,2*a*p.2-b*b*p.1)

theorem intPair_cast (z : ℚ) (n : ℕ) :
    (((intPair z.num z.den n).1:ℤ):ℚ) = (z.den:ℚ)^n*(Momentos26.Cert11.chebPair z n).1 ∧
    (((intPair z.num z.den n).2:ℤ):ℚ) = (z.den:ℚ)^(n+1)*(Momentos26.Cert11.chebPair z n).2 := by
  have hz : (z.num:ℚ) = (z.den:ℚ)*z := by
    have H := Rat.num_div_den z
    have hd : (z.den:ℚ) ≠ 0 := by exact_mod_cast z.den_nz
    field_simp at H
    linear_combination H
  induction n with
  | zero =>
    constructor
    · norm_num [intPair,Momentos26.Cert11.chebPair]
    · change (z.num:ℚ) = (z.den:ℚ)^1*z
      rw [pow_one]
      exact hz
  | succ n ih =>
    simp only [intPair,Momentos26.Cert11.chebPair,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    constructor
    · exact ih.2
    · rw [ih.1,ih.2,hz,pow_succ (z.den:ℚ) (n+1),pow_succ (z.den:ℚ) n]
      ring

def commonCheb (z : ℚ) (d : Fin 20) : ℤ :=
  (intPair z.num z.den (d.val+1)).1 * (z.den:ℤ)^(19-d.val)

theorem commonCheb_cast (z : ℚ) (d : Fin 20) :
    (commonCheb z d:ℚ) = (z.den:ℚ)^20 * Momentos26.Cert11.chebQ (d.val+1) z := by
  unfold commonCheb Momentos26.Cert11.chebQ
  push_cast
  rw [(intPair_cast z (d.val+1)).1]
  have hd := d.isLt
  have he : d.val+1+(19-d.val)=20 := by omega
  calc
    (z.den:ℚ)^(d.val+1)*(Momentos26.Cert11.chebPair z (d.val+1)).1*(z.den:ℚ)^(19-d.val) =
        (z.den:ℚ)^(d.val+1)*(z.den:ℚ)^(19-d.val)*(Momentos26.Cert11.chebPair z (d.val+1)).1 := by ring
    _ = _ := by rw [←pow_add,he]

def intVec (z : ℚ) : Vector ℤ 20 :=
  Vector.ofFn (commonCheb z)

def intScore (i : Fin 10) (k : Fin 7) (w z : ℚ) (v : Vector ℤ 20) : ℚ :=
  hq k*w+s i k+ ((∑ d : Fin 20,slopesI i k d*v[d.val]):ℤ) / (100000*(z.den:ℚ)^20)

theorem intScore_eq (i : Fin 10) (k : Fin 7) (w z : ℚ) :
    intScore i k w z (intVec z) =
    hq k*w+s i k+∑ d : Fin 20,lam i k d*Momentos26.Cert11.chebQ (d.val+1) z := by
  unfold intScore intVec
  congr 1
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro d _
  rw [Vector.getElem_ofFn]
  rw [commonCheb_cast]
  unfold lam
  have hd : (z.den:ℚ) ≠ 0 := by exact_mod_cast z.den_nz
  field_simp

def intEnv (i : Fin 10) (j : Fin 4) (y R T : ℚ) : ℚ :=
  let z := (T*xq j+15*(yq j+y))/(2*F i)
  let w := B*(yq j+y)-A R T*xq j
  let v := intVec z
  (List.finRange 7).foldr (fun k a => max (intScore i k w z v) a) 0

theorem intEnv_eq (i : Fin 10) (j : Fin 4) (y R T : ℚ) :
    intEnv i j y R T=turboEnv i j y R T := by
  unfold intEnv turboEnv
  simp only [intScore_eq,chebVec_eq]

-- Round only upwards, so each exact rational value is dominated.
def ceilEnv (i : Fin 10) (j : Fin 4) (y R T : ℚ) : ℤ := ⌈100000000*intEnv i j y R T⌉
theorem ceilEnv_le (i : Fin 10) (j : Fin 4) (y R T : ℚ) :
    turboEnv i j y R T ≤ (ceilEnv i j y R T:ℚ)/100000000 := by
  unfold ceilEnv
  rw [←intEnv_eq]
  apply (le_div_iff₀ (by norm_num : (0:ℚ)<100000000)).mpr
  rw [mul_comm]
  exact Int.le_ceil _

def fastTrap (i : Fin 10) (j : Fin 4) (R T : ℚ) : ℚ :=
  dq j/(meshes i)*((ceilEnv i j (mesh i j 0) R T+ceilEnv i j (mesh i j (meshes i)) R T+
    2*(∑ k ∈ range (meshes i-1),ceilEnv i j (mesh i j (k+1)) R T):ℤ):ℚ)/200000000

theorem turboTrap_le (i : Fin 10) (j : Fin 4) (R T : ℚ) :
    turboTrap i j R T ≤ fastTrap i j R T := by
  have h0 := ceilEnv_le i j (mesh i j 0) R T
  have h1 := ceilEnv_le i j (mesh i j (meshes i)) R T
  have H := sum_le_sum (s:=range (meshes i-1)) (fun k _ => ceilEnv_le i j (mesh i j (k+1)) R T)
  rw [←sum_div] at H
  unfold turboTrap fastTrap
  push_cast
  have hq : 0 ≤ dq j/(meshes i) := by
    apply div_nonneg
    · fin_cases j <;> norm_num [dq]
    · positivity
  have hE := mul_le_mul_of_nonneg_left (show
      (turboEnv i j (mesh i j 0) R T + turboEnv i j (mesh i j (meshes i)) R T)/2+
          (∑ k ∈ range (meshes i-1),turboEnv i j (mesh i j (k+1)) R T) ≤
      ((ceilEnv i j (mesh i j 0) R T:ℚ)+(ceilEnv i j (mesh i j (meshes i)) R T:ℚ)+
        2*(∑ k ∈ range (meshes i-1),(ceilEnv i j (mesh i j (k+1)) R T:ℚ)))/200000000 by
      linarith only [h0,h1,H]) hq
  linear_combination hE

def fastTotal (i : Fin 10) (R T : ℚ) : ℚ :=
  10.0304*A R T+3*7.21075*B+fac i+par+77/33400+0.000041+tangent i-offset i+
    (∑ j,(fastTrap i j R T+errY i j))+7*errT i
theorem turboTotal_le (i : Fin 10) (R T : ℚ) : turboTotal i R T ≤ fastTotal i R T := by
  unfold turboTotal fastTotal
  have H := sum_le_sum (s:=(univ : Finset (Fin 4))) (fun j _ =>
    add_le_add_right (turboTrap_le i j R T) (errY i j))
  linarith only [H]

end Cubic850.N32.Corners33
#print axioms Cubic850.N32.Corners33.turboTotal_le
