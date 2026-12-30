import Data33
import Coste33
namespace Cubic850.N32.Corners33
open Finset
def low (i : Fin 10) : ℚ := (lowsI i:ℚ)/1000
def high (i : Fin 10) : ℚ := (highsI i:ℚ)/1000
def rval (r : Fin 2) : ℚ := if r.val=0 then 11.69 else 11.725
def tval (i : Fin 10) (v : Fin 2) : ℚ := if v.val=0 then low i else high i
def A (R T : ℚ) : ℚ := (R-T*(15849624/10000000)/2)/15
def F (i : Fin 10) : ℚ := (1545135/100000+high i/2)/2
def B : ℚ := 1584964/1000000
def ρ : ℚ := 9999/10000
def Lg : ℚ := 6931/10000
def Ug : ℚ := 6932/10000
def s (i : Fin 10) (k : Fin 7) : ℚ := (offsetsI i k:ℚ)/100000
def lam (i : Fin 10) (k : Fin 7) (d : Fin 20) : ℚ := (slopesI i k d:ℚ)/100000
def xq (j : Fin 4) : ℚ := j.val-3/2
def yq (j : Fin 4) : ℚ := cq j-103/100
def hq (k : Fin 7) : ℚ := k.val-3
def score (i : Fin 10) (k : Fin 7) (j : Fin 4) (y R T : ℚ) : ℚ :=
  hq k*(B*(yq j+y)-A R T*xq j)+s i k+
    ∑ d : Fin 20,lam i k d*Momentos26.Cert11.chebQ (d.val+1)
      ((T*xq j+15*(yq j+y))/(2*F i))
def envelope (i : Fin 10) (j : Fin 4) (y R T : ℚ) : ℚ :=
  (List.finRange 7).foldr (fun k a => max (score i k j y R T) a) 0
def mesh (i : Fin 10) (j : Fin 4) (k : ℕ) : ℚ := -dq j/2+k*(dq j/(meshes i))
def trap (i : Fin 10) (j : Fin 4) (R T : ℚ) : ℚ :=
  dq j/(meshes i)*(∑ k ∈ range (meshes i),(envelope i j (mesh i j k) R T+envelope i j (mesh i j (k+1)) R T)/2)
def fac (i : Fin 10) : ℚ :=
  ∑ k : Fin 7,(aq k)^2/2*((logpowers i k:ℚ)/1000+3/(2*Lg))
def par : ℚ := (∑ k : Fin 7,(aq k)^2)*(1/ρ-1)/(2*Lg)
def tangent (i : Fin 10) : ℚ :=
  ∑ k : Fin 7,∑ d : Fin 20,(lam i k d)^2*(d.val+1)*Ug/(4*ρ^(d.val+1))
def offset (i : Fin 10) : ℚ := ∑ k : Fin 7,aq k*s i k
def errY (i : Fin 10) (j : Fin 4) : ℚ :=
  dq j*(curvatureY i:ℚ)*(dq j/(meshes i))^2/8+dq j*(curvatureY i:ℚ)/(8*(33400:ℚ)^2)
def errT (i : Fin 10) : ℚ := (curvatureT i:ℚ)*(high i-low i)^2/8
def total (i : Fin 10) (R T : ℚ) : ℚ :=
  10.0304*A R T+3*7.21075*B+fac i+par+77/33400+0.000041+tangent i-offset i+
    (∑ j,(trap i j R T+errY i j))+7*errT i
def Params (i : Fin 10) : Prop :=
  0 ≤ low i ∧ low i < high i ∧ high i ≤ 0.22 ∧ 0 < F i ∧ 0 < meshes i ∧
  ∀ k : Fin 7,1 ≤ F i/aq k ∧ (F i/aq k)^1000 ≤ (2:ℚ)^(logpowers i k) ∧
      (∑ d : Fin 20, |lam i k d| * ((d.val+1:ℕ):ℚ)^2*
        (((d.val+1:ℕ):ℚ)^2-1)/3*(15/(2*F i))^2) ≤ (curvatureY i:ℚ) ∧
      (∑ d : Fin 20, |lam i k d| * ((d.val+1:ℕ):ℚ)^2*
        (((d.val+1:ℕ):ℚ)^2-1)/3*(3/2/(2*F i))^2) ≤ (curvatureT i:ℚ)
theorem valid_params : ∀ i,Params i := by
  unfold Params
  native_decide
end Cubic850.N32.Corners33
#print axioms Cubic850.N32.Corners33.valid_params
