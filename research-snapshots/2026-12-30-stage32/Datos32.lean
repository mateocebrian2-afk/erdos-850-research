import Perfil32
import Envolvente28

namespace Cubic850.N32
open Finset Set Real Momentos26 N30
set_option maxHeartbeats 1500000

def sq : Fin 7 → ℚ := ![12/100000,-226156/100000,-416706/100000,-554571/100000,-622704/100000,-638150/100000,-618000/100000]
def lq : Fin 7 → Fin 3 → ℚ := ![
  ![21636/100000,1492/100000,12869/100000],
  ![61242/100000,36644/100000,41605/100000],
  ![97422/100000,60610/100000,62467/100000],
  ![113387/100000,72307/100000,72306/100000],
  ![97420/100000,62464/100000,60607/100000],
  ![61236/100000,41598/100000,36637/100000],
  ![21649/100000,12880/100000,1503/100000]]
def cq : Fin 4 → ℚ := ![84/100,96/100,110/100,122/100]
def dq : Fin 4 → ℚ := ![158018/100000,192018/100000,192018/100000,158018/100000]
def aq : Fin 7 → ℚ := ![24/100,93/100,147/100,172/100,147/100,93/100,24/100]
def r3 (i : Fin 4) : Fin 3 := ⟨i.val%3,Nat.mod_lt _ (by decide)⟩

def fq (i : Fin 4) (k : Fin 7) (z : ℚ) : ℚ :=
  21636/100000-((k.val:ℚ)*(cq i+z)+sq k+lq k (r3 i))

def envq (i : Fin 4) (z : ℚ) : ℚ :=
  (List.finRange 7).foldr (fun k a => max (fq i k z) a) 0

def trq (i : Fin 4) : ℚ :=
  dq i/512 * (∑ j ∈ range 512,
    (envq i (-dq i/2+j*(dq i/512))+envq i (-dq i/2+(j+1)*(dq i/512)))/2)

theorem certTrap : (∑ i,trq i) ≤ (1463253/100000:ℚ) := by
  native_decide

noncomputable def fr (i : Fin 4) (k : Fin 7) (z : ℝ) : ℝ :=
  21636/100000-((k.val:ℝ)*((cq i:ℝ)+z)+(sq k:ℝ)+(lq k (r3 i):ℝ))

noncomputable def envr (i : Fin 4) (z : ℝ) : ℝ :=
  envList (List.finRange 7) (fr i) z

theorem envr_cast (i : Fin 4) (z : ℚ) : (envq i z:ℝ) = envr i z := by
  have H (l : List (Fin 7)) :
      ((l.foldr (fun k a => max (fq i k z) a) 0 : ℚ):ℝ) = envList l (fr i) (z:ℝ) := by
    induction l with
    | nil => simp [envList]
    | cons k l ih =>
      simp only [List.foldr_cons,envList,Rat.cast_max]
      rw [ih]
      congr 1
      unfold fq fr
      push_cast
      norm_num
  exact H _

theorem envr_nonneg (i : Fin 4) (z : ℝ) : 0 ≤ envr i z :=
  (envList_bound _ _ _).1

theorem envr_ge (i : Fin 4) (k : Fin 7) (z : ℝ) : fr i k z ≤ envr i z :=
  (envList_bound _ _ _).2 k (by simp)

theorem envr_cont (i : Fin 4) : Continuous (envr i) := by
  apply envList_cont
  intro k _
  unfold fr
  fun_prop

theorem envr_convex (i : Fin 4) (a b : ℝ) :
    ConvexOn ℝ (Icc a b) (fun z => envr i z+0*z^2/2) := by
  apply envList_convex _ _ (by norm_num : (0:ℝ) ≤ 0)
  intro k _
  constructor
  · exact convex_Icc _ _
  · intro x hx y hy u v hu hv huv
    simp only [fr,zero_mul,zero_div,add_zero,smul_eq_mul]
    nlinarith only [congrArg (fun w : ℝ => w*(21636/100000-((k.val:ℝ)*(cq i:ℝ)+(sq k:ℝ)+(lq k (r3 i):ℝ)))) huv]

theorem trr_cast (i : Fin 4) :
    (trq i:ℝ) = (dq i:ℝ)/512 * (∑ j ∈ range 512,
        (envr i (-(dq i:ℝ)/2+j*((dq i:ℝ)/512))+
         envr i (-(dq i:ℝ)/2+(j+1)*((dq i:ℝ)/512)))/2) := by
  unfold trq
  push_cast
  simp only [envr_cast]
  push_cast
  rfl
  
theorem heightBound {n : ℕ} (hn : 334 ≤ n) (i : Fin 4) :
    (heights n i:ℝ)/(100*n:ℝ) ≤ (dq i:ℝ) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hh : (334:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  fin_cases i <;> norm_num [heights,dq,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> linarith

theorem centerIdentity {n : ℕ} (hn : 334 ≤ n) (i : Fin 4) (m : ℕ) :
    (shifts n i:ℝ)+m = (100*n:ℝ)*
       ((cq i:ℝ)+((m:ℝ)-(heights n i-1)/2)/(100*n:ℝ))+5/2 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  fin_cases i <;> norm_num [shifts,heights,cq,Matrix.cons_val_zero,Matrix.cons_val_succ] <;>
    field_simp <;> ring

/-- Finite rational upper certificate for the negative lower dual.
The sign and the nonnegative envelope are important: only the selected
minor's points are summed, and no completeness of the minor is assumed. -/
theorem envr_sum {n : ℕ} (hn : 334 ≤ n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) :
    (∑ j,envr (l j) (((m j:ℝ)-(heights n (l j)-1)/2)/(100*n:ℝ)))/(100*n:ℝ)
      ≤ 14.63253 := by
  have H := variableTrap (heights n) l m hm hi envr envr_cont envr_nonneg
    (100*n:ℝ) (by positivity) (fun i => (dq i:ℝ)) (fun _ => 0)
    (heightBound hn) (by intro i;norm_num)
    (fun i => envr_convex i _ _) 512 (by decide)
  norm_num only [Nat.cast_ofNat,mul_zero,zero_mul,zero_div,add_zero] at H
  simp_rw [←trr_cast] at H
  have hc : ((∑ i,trq i : ℚ):ℝ) ≤ ((1463253/100000 : ℚ):ℝ) := by exact_mod_cast certTrap
  norm_num at hc
  exact H.trans (by linarith only [hc])

end Cubic850.N32
#print axioms Cubic850.N32.envr_sum
