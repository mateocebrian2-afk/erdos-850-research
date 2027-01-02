import CoreSlow113

/-! The common endpoint factor T divides two simultaneous central differences.
The height of the reduced step does not occur in the bound. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

theorem liftSlow113 {x y s k b A B : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : 0<s) (hk : s<k) (e : s*(x+1)^3=(y+1)*k)
    (hb : b=x ∨ b=x+2) (eb : b=A*B) (hB : B∣y-x) :
    (x*(x+2)).gcd (y-x)<2*s*A*(x+1) := by
  let T := (x*(x+2)).gcd (y-x)
  let g := (x+1).gcd (y+1)
  let d := (x+1)/g
  let n := (y+1)/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have ex : x+1=d*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have ey : y+1=n*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hd : 0<d := Nat.pos_of_mul_pos_right (b:=g) (by omega)
  have hdn : d<n := Nat.lt_of_mul_lt_mul_right (show d*g<n*g by omega)
  have hcn : d.Coprime n := Nat.coprime_div_gcd_div_gcd hg
  have hT : T∣x*(x+2) := Nat.gcd_dvd_left _ _
  have htc : T.Coprime (x+1) :=
    ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).mul_left
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (x+1))).symm).of_dvd_left hT
  rw [ex] at htc
  have htn : T∣n-d := by
    apply (htc.of_dvd_right (dvd_mul_left _ _)).dvd_of_dvd_mul_right
    rw [Nat.sub_mul,←ey,←ex,show y+1-(x+1)=y-x by omega]
    exact Nat.gcd_dvd_right _ _
  have ekn : k*n=s*d*(x+1)^2 := by
    apply Nat.mul_right_cancel hg
    conv => lhs;rw [mul_assoc,←ey,mul_comm,←e]
    rw [ex];ring
  have htk : T∣k-s := by
    have hh : k*(n-d)+d*(k-s)=s*d*(x*(x+2)) := by
      have hh1 := congrArg (k * ·) (show n=n-d+d by omega)
      have hh2 := congrArg (d * ·) (show k=k-s+s by omega)
      dsimp only at hh1 hh2
      linarith only [ekn,hh1,hh2]
    apply (htc.of_dvd_right (dvd_mul_right _ _)).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right htn k)).mp
    rw [hh]
    exact dvd_mul_of_dvd_right hT _
  have hbB : B∣T := by
    apply Nat.dvd_gcd _ hB
    have hh : B∣b := eb.symm ▸ dvd_mul_left _ _
    rcases hb with rfl|rfl
    · exact dvd_mul_of_dvd_left hh _
    exact dvd_mul_of_dvd_right hh _
  have hdg : n∣s*g^2 := by
    apply (hcn.symm.pow_right 3).dvd_of_dvd_mul_left
    rw [show d^3*(s*g^2)=s*d*(x+1)^2 by rw [ex];ring,←ekn]
    exact dvd_mul_left _ _
  have hdiv : n∣s*(x+1)^2 := by
    rw [ex,show s*(d*g)^2=d^2*(s*g^2) by ring]
    exact dvd_mul_of_dvd_right hdg _
  have hle : d^2*n≤s*(x+1)^2 := by
    rw [ex,show s*(d*g)^2=d^2*(s*g^2) by ring]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hdg)
  have ha : 0<A := Nat.pos_of_mul_pos_right (b:=B) (by omega)
  have hbound := boundSlow113 (by omega : 1<x+1) hs hd hdn ha
    (by omega : b+1=x+1 ∨ x+1+1=b) eb (hbB.trans htn) ekn hle hdiv
  have hl1 := Nat.le_of_dvd (show 0<k-s by omega) htk
  have hl2 := Nat.le_of_dvd (show 0<n-d by omega) htn
  exact lt_of_lt_of_le (show T<min k n by omega) hbound

end Stage113
