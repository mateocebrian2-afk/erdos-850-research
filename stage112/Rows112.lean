import Global111

/-! Common data for all three positions after reducing their ratios. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

def den112 (x y i : ℕ) := part95 (x+i) (y+i) 1
def num112 (x y i : ℕ) := den112 y x i
def poly112 (x u v i : ℕ) :=
  if i=0 then u*((x+1)*(x+2))+v
  else if i=1 then u*(x*(x+2))+v
  else u*(x*(x+1))+v

theorem row112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (_hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (_hu : 0<u) (_hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {i : ℕ} (hi : i≤2) :
    let d := den112 x y i
    let n := num112 x y i
    0<d ∧ d<n ∧ d.Coprime n ∧ d∣x+i ∧ n∣y+i ∧ d∣v ∧
      (x+i)*n=(y+i)*d ∧ (v/d)*n=poly112 x u v i ∧ n ≡ d [MOD u] := by
  intro d n
  let g := (x+i).gcd (y+i)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : g*d=x+i := by
    unfold d den112 part95
    rw [pow_one]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hn : g*n=y+i := by
    unfold n num112 den112 part95
    rw [pow_one,Nat.gcd_comm (y+i)]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hd0 : 0<d := Nat.pos_of_mul_pos_left (a:=g) (by omega)
  have hdn : d<n := Nat.lt_of_mul_lt_mul_left (show g*d<g*n by omega)
  have hcop : d.Coprime n := by
    unfold d n num112 den112 part95
    rw [pow_one,pow_one,Nat.gcd_comm (y+i)]
    exact Nat.coprime_div_gcd_div_gcd hg
  have hx' : d∣x+i := ⟨g,by rw [mul_comm,hd]⟩
  have hy' : n∣y+i := ⟨g,by rw [mul_comm,hn]⟩
  have hr : (x+i)*n=(y+i)*d := by rw [←hd,←hn,mul_right_comm]
  have hvy : v*y=u*block95 x+v*x := by rw [←he,←mul_add,Nat.sub_add_cancel hxy.le]
  have hp : v*(y+i)=(x+i)*poly112 x u v i := by
    unfold block95 at hvy
    interval_cases i <;> norm_num [poly112] <;> linarith only [hvy]
  have hw : v*n=d*poly112 x u v i := by
    apply Nat.mul_left_cancel (show 0<x+i by omega)
    rw [mul_left_comm,hr,←mul_assoc,hp]
    ring
  have hdv : d∣v := hcop.dvd_of_dvd_mul_right (hw.symm ▸ dvd_mul_right _ _)
  have hf : (v/d)*n=poly112 x u v i := by
    apply Nat.mul_left_cancel hd0
    rw [←mul_assoc,Nat.mul_div_cancel' hdv,hw]
  have hdiff : u∣poly112 x u v i-v := by
    unfold poly112
    split_ifs <;> rw [Nat.add_sub_cancel] <;> exact dvd_mul_right _ _
  rw [←hf] at hdiff
  have hmu : u.Coprime (v/d) := hc.of_dvd_right (Nat.div_dvd_of_dvd hdv)
  have hvd : v/d*d=v := Nat.div_mul_cancel hdv
  have hmod : u∣n-d := by
    apply hmu.dvd_of_dvd_mul_left
    rwa [Nat.mul_sub,hvd]
  exact ⟨hd0,hdn,hcop,hx',hy',hdv,hr,hf,((Nat.modEq_iff_dvd' hdn.le).mpr hmod).symm⟩

end Stage112
