import SlabData32
import Perfil11_28
namespace Cubic850.N32.Slabs
open Finset
def low (i : Fin 26) : ℚ := (22+i.val)/100
def high (i : Fin 26) : ℚ := (23+i.val)/100
def A (i : Fin 26) : ℚ := (11725/1000-low i*(15849624/10000000)/2)/15
def F (i : Fin 26) : ℚ := (1545135/100000+high i/2)/2
def B : ℚ := 1584964/1000000
def ρ : ℚ := 9999/10000
def Lg : ℚ := 6931/10000
def Ug : ℚ := 6932/10000
def s (i : Fin 26) (k : Fin 7) : ℚ := (offsetsI i k:ℚ)/100000
def lam (i : Fin 26) (k : Fin 7) (d : Fin 10) : ℚ := (slopesI i k d:ℚ)/100000
def xq (j : Fin 4) : ℚ := j.val-3/2
def yq (j : Fin 4) : ℚ := cq j-103/100
def hq (k : Fin 7) : ℚ := k.val-3
def score (i : Fin 26) (k : Fin 7) (j : Fin 4) (y T : ℚ) : ℚ :=
  hq k*(B*(yq j+y)-A i*xq j)+s i k+
    ∑ d : Fin 10,lam i k d*Momentos26.Cert11.chebQ (d.val+1)
      ((T*xq j+15*(yq j+y))/(2*F i))
def envelope (i : Fin 26) (j : Fin 4) (y : ℚ) : ℚ :=
  (List.finRange 7).foldr (fun k a => max (max (score i k j y (low i)) (score i k j y (high i))) a) 0
def mesh (j : Fin 4) (k : ℕ) : ℚ := -dq j/2+k*(dq j/512)
def trap (i : Fin 26) (j : Fin 4) : ℚ :=
  dq j/512*(∑ k ∈ range 512,(envelope i j (mesh j k)+envelope i j (mesh j (k+1)))/2)
def fac (i : Fin 26) : ℚ :=
  ∑ k : Fin 7,(aq k)^2/2*((logpowers i k:ℚ)/1000+3/(2*Lg))
def par : ℚ := (∑ k : Fin 7,(aq k)^2)*(1/ρ-1)/(2*Lg)
def tangent (i : Fin 26) : ℚ :=
  ∑ k : Fin 7,∑ d : Fin 10,(lam i k d)^2*(d.val+1)*Ug/(4*ρ^(d.val+1))
def offset (i : Fin 26) : ℚ := ∑ k : Fin 7,aq k*s i k
def errY (i : Fin 26) (j : Fin 4) : ℚ :=
  dq j*(curvatureY i:ℚ)*(dq j/512)^2/8+dq j*(curvatureY i:ℚ)/(8*(33400:ℚ)^2)
def errT (i : Fin 26) : ℚ := (curvatureT i:ℚ)*(high i-low i)^2/8
def total (i : Fin 26) : ℚ :=
  10.0304*A i+3*7.21127*B+fac i+par+119/33400+0.00004+tangent i-offset i+
    (∑ j,(trap i j+errY i j))+7*errT i
def Params (i : Fin 26) : Prop :=
  0 ≤ A i ∧ 0 < F i ∧
  ∀ k : Fin 7,1 ≤ F i/aq k ∧ (F i/aq k)^1000 ≤ (2:ℚ)^(logpowers i k) ∧
      (∑ d : Fin 10, |lam i k d| * ((d.val+1:ℕ):ℚ)^2*
        (((d.val+1:ℕ):ℚ)^2-1)/3*(15/(2*F i))^2) ≤ (curvatureY i:ℚ) ∧
      (∑ d : Fin 10, |lam i k d| * ((d.val+1:ℕ):ℚ)^2*
        (((d.val+1:ℕ):ℚ)^2-1)/3*(3/2/(2*F i))^2) ≤ (curvatureT i:ℚ)
theorem valid_params : ∀ i,Params i := by
  unfold Params
  native_decide
end Cubic850.N32.Slabs
#print axioms Cubic850.N32.Slabs.valid_params
