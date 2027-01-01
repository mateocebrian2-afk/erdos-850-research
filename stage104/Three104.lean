import GapDet98
import Heavy96

/-! A central decrease and the reduced common step consume disjoint
prime powers in the gap. After extracting both, the remaining cube
has to account for every rise beyond three. -/
namespace Stage104
open Stage95 Stage96 Stage97 Stage98
set_option maxHeartbeats 1500000

def central104 (x y k : ℕ) :=
  Nat.gcd (y-x) ((part95 (x+1) (y+1) 1)^k)

theorem centralCop104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (k : ℕ) :
    (central104 x y k * reducedStep96 x y m) ∣ y-x ∧
    (central104 x y k * reducedStep96 x y m).Coprime (tail95 y x 1) := by
  let h := central104 x y k
  let t := reducedStep96 x y m
  let d := part95 (x+1) (y+1) 1
  have hd : h∣d^k := Nat.gcd_dvd_right _ _
  have hh : h∣y-x := Nat.gcd_dvd_left _ _
  have hc := commonCoprime97 hx hxy hm
  have hdt : d.Coprime t := Nat.Coprime.of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) hc
  have hht : h.Coprime t := Nat.Coprime.of_dvd_left hd (hdt.pow_left k)
  have ht : t∣y-x := by
    have hv : t ∣ localStep97 x y 1 := by
      unfold t
      rw [←commonStep97 hx hxy hm]
      exact Nat.gcd_dvd_right _ _
    have he : (x+1).gcd (y+1) * localStep97 x y 1 = y-x := by
      rw [localStep97,Nat.mul_sub,(reduce98 _ _).2,(reduce98 _ _).1]
      omega
    rw [←he]
    exact dvd_mul_of_dvd_right hv _
  refine ⟨hht.mul_dvd_of_dvd_of_dvd hh ht,
    Nat.Coprime.mul_left ?_ (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hc).symm⟩
  have hc1 : h.Coprime (part95 (y+1) (x+1) 1) := Nat.Coprime.of_dvd_left hd
    (((reducedPos98 (by omega : 0<x+1) (by omega : x+1<y+1)).2.2).pow_left k)
  have hp {p : ℕ} (hpr : p.Prime) (hhp : p∣h) : p∣y+1 := by
    have hd' : d∣x+1 := ⟨_,(reduce98 (x+1) (y+1)).1.symm.trans (mul_comm _ _)⟩
    rw [show y+1=x+1+(y-x) by omega]
    exact dvd_add ((hpr.dvd_of_dvd_pow (hhp.trans hd)).trans hd') (hhp.trans hh)
  have hc0 : h.Coprime (part95 y x 1) := by
    apply Nat.coprime_of_dvd
    intro p hpr hhp he
    have hd' : p∣y := he.trans ⟨_,(reduce98 y x).1.symm.trans (mul_comm _ _)⟩
    exact hpr.not_dvd_one ((Nat.dvd_add_right hd').mp (hp hpr hhp))
  have hc2 : h.Coprime (part95 (y+2) (x+2) 1) := by
    apply Nat.coprime_of_dvd
    intro p hpr hhp he
    have hd' : p∣y+2 := he.trans ⟨_,(reduce98 (y+2) (x+2)).1.symm.trans (mul_comm _ _)⟩
    exact hpr.not_dvd_one ((Nat.dvd_add_right (hp hpr hhp)).mp hd')
  exact (hc0.mul_right hc1).mul_right hc2

theorem mixedDiv104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (k a : ℕ) :
    (central104 x y k)^a * (reducedStep96 x y m)^(a+1) * block95 y ∣
      edge96 x * tail95 y x (a+1) * (y-x)^(a+1) := by
  let h := central104 x y k
  let t := reducedStep96 x y m
  let N := tail95 y x 1
  let S := tail95 y x (a+1)
  let g := Nat.gcd N ((y-x)^a)
  obtain ⟨hd,hc⟩ := centralCop104 hx hxy hm k
  have hh : (h*t)^a * g ∣ (y-x)^a :=
    (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left _ _) (hc.pow_left a)).mul_dvd_of_dvd_of_dvd
      (pow_dvd_pow_of_dvd hd a) (Nat.gcd_dvd_right _ _)
  have he : 2∣y-x := by
    have := upperRadMod96 (hx.trans hxy)
    rw [hm]
    exact dvd_mul_of_dvd_right (by omega : 2∣upperRad95 y) _
  have hn : S*g=N := collapse95 (δ:=y-x) (hx.trans hxy) hx (Or.inr (by omega)) (by omega) a
  have hu : edge96 x*N*(y-x)=t*block95 y := upperScaleEq97 hx hxy hm
  have hf : h^a * t^(a+1) * block95 y = (edge96 x*S*(y-x))*((h*t)^a*g) := by
    calc
      _ = (h*t)^a * (t*block95 y) := by ring
      _ = _ := by rw [←hu,←hn]; ring
  rw [hf,show edge96 x * tail95 y x (a+1) * (y-x)^(a+1) =
    (edge96 x*S*(y-x))*(y-x)^a by unfold S; ring]
  exact mul_dvd_mul (dvd_refl _) hh

private theorem residueSize104 {X Y C R : ℕ} (hx : 1<X) (hxy : X<Y) (hc : 0<C)
    (he : R*(Y^3-Y) = C*(Y-X)^3) : R<C ∧ (C-R)*Y<3*C*X := by
  let d := Y-X
  have hd : Y=X+d := by unfold d; omega
  have hd' : 0<d := by omega
  have hh : Y^3-Y = (Y-1)*Y*(Y+1) := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 1≤Y by omega)
    rw [hz,show 1+z-1=z by omega]
    apply Nat.sub_eq_of_eq_add
    ring
  have hl : d^3 < Y^3-Y := by
    rw [hh]
    have hv : d^3< (d+1)^3 := Nat.pow_lt_pow_left (by omega) (by decide)
    exact hv.trans_le (by rw [show (d+1)^3=(d+1)*(d+1)*(d+1) by ring]
                          exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  have hr : R<C := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Y^3-Y)
    rw [he]
    exact Nat.mul_lt_mul_of_pos_left hl hc
  refine ⟨hr,?_⟩
  have hu : Y^3-Y < d^3 + 3*X*((Y-1)*(Y+1)) := by
    rw [hh]
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 2≤X by omega)
    rw [hd,ha,show 2+a+d-1=1+a+d by omega]
    nlinarith [show 0≤a^2*d by positivity,show 0≤a*d^2 by positivity,
      show 0≤a^3 by positivity, show 0≤a*d by positivity]
  apply Nat.lt_of_mul_lt_mul_right (a:=(Y-1)*(Y+1))
  refine Nat.lt_of_add_lt_add_left (show R*(Y^3-Y)+(C-R)*Y*((Y-1)*(Y+1)) < R*(Y^3-Y)+3*C*X*((Y-1)*(Y+1)) from ?_)
  calc
    _ = C*(Y^3-Y) := by
      rw [mul_assoc (C-R),show Y*((Y-1)*(Y+1))=Y^3-Y by rw [hh]; ring,
        ←add_mul,Nat.add_sub_of_le hr.le]
    _ < C * (d^3 + 3*X*((Y-1)*(Y+1))) := Nat.mul_lt_mul_of_pos_left hu hc
    _ = _ := by rw [he]; unfold d; ring

/-- The factor on the left occurs regardless of the size of the
largest multiplicity increase. The height bound uses its residue. -/
theorem centerCost104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (k : ℕ) :
    let M := (central104 x y k)^2 * (reducedStep96 x y m)^3
    let C := edge96 x * tail95 y x 3
    M < C ∧ ((C-1)%M+1)*(y+1)<3*C*(x+1) := by
  let M := (central104 x y k)^2 * (reducedStep96 x y m)^3
  let C := edge96 x * tail95 y x 3
  have hc : 0<C := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx) (tailPos95 (hx.trans hxy) x 3)
  obtain ⟨z,hz⟩ := mixedDiv104 hx hxy hm k 2
  have he : M*z * ((y+1)^3-(y+1)) = C * ((y+1)-(x+1))^3 := by
    rw [show (y+1)-(x+1)=y-x by omega,
      show (y+1)^3-(y+1)=block95 y by apply Nat.sub_eq_of_eq_add; unfold block95; ring]
    exact (mul_right_comm _ _ _).trans hz.symm
  obtain ⟨hr,hl⟩ := residueSize104 (by omega : 1<x+1) (by omega) hc he
  have hz0 : 0<z := by
    have hu : 0<C*(y-x)^3 := Nat.mul_pos hc (pow_pos (by omega) _)
    change C*(y-x)^3=M*block95 y*z at hz
    rw [hz] at hu
    exact Nat.pos_of_mul_pos_left hu
  have hm' : M≤M*z := Nat.le_mul_of_pos_right _ hz0
  have hu : (C-1)%M+1 ≤ C-M*z := by
    rw [show C-1=(C-M*z-1)+M*z by omega,Nat.add_mul_mod_self_left]
    have := Nat.mod_le (C-M*z-1) M
    omega
  exact ⟨hm'.trans_lt hr,(Nat.mul_le_mul_right _ hu).trans_lt hl⟩


private theorem supportCentral104 {x y h k : ℕ} (hx : 0<x) (hxy : x<y)
    (hh : h ∣ y+1) (hd : h ∣ (part95 (x+1) (y+1) 1)^k) :
    h ∣ central104 x y k := by
  have hc : h.Coprime (part95 (y+1) (x+1) 1) := Nat.Coprime.of_dvd_left hd
    (((reducedPos98 (by omega : 0<x+1) (by omega : x+1<y+1)).2.2).pow_left k)
  have hg : h ∣ (x+1).gcd (y+1) := hc.dvd_of_dvd_mul_right
    (by rw [(reduce98 (x+1) (y+1)).2]; exact hh)
  have hl : h ∣ y-x := by
    simpa using Nat.dvd_sub hh (hg.trans (Nat.gcd_dvd_left _ _))
  exact Nat.dvd_gcd hl hd

/-- The full upper prime powers of all decreases at the center fit
simultaneously. The factor h may itself be composite. -/
theorem centerPowers104 {x y m h k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hh : h ∣ y+1) (hd : h ∣ (part95 (x+1) (y+1) 1)^k) :
    h^2 * (reducedStep96 x y m)^3 < edge96 x * tail95 y x 3 := by
  have he := supportCentral104 hx hxy hh hd
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (show 0<y-x by omega)) he) 2)).trans_lt
    (centerCost104 hx hxy hm k).1

/-- A candidate prime too large for the cubic budget must be missing
from the upper block. -/
theorem costEscape104 {x y m p : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hp : p.Prime)
    (hd : p ∣ part95 (x+1) (y+1) 1)
    (hs : edge96 x * tail95 y x 3 ≤ p^2 * (reducedStep96 x y m)^3) :
    Escape96 x y p := by
  have hpx : p ∣ x+1 := hd.trans ⟨_,(reduce98 (x+1) (y+1)).1.symm.trans (mul_comm _ _)⟩
  apply siteEscape96 hxy (by decide : 1≤2) hp hpx
  intro hh
  exact (centerPowers104 hx hxy hm hh (show p∣(part95 (x+1) (y+1) 1)^1 by simpa)).not_ge hs



/-- The factor extracted from the center also forces larger jumps
when measured against an arbitrary cap a+3. -/
theorem capCost104 {x y m h k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hh : h ∣ y+1) (hd : h ∣ (part95 (x+1) (y+1) 1)^k)
    (a : ℕ) (hu : ∀ i : ℕ, i≤2 → y+i ∣ (x+i)^(a+3)) :
    h^(a+2)*(reducedStep96 x y m)^(a+3) < edge96 x * (y-x)^a := by
  have he := supportCentral104 hx hxy hh hd
  have ht := mixedDiv104 hx hxy hm k (a+2)
  have part (i : ℕ) (hi : i≤2) : part95 (y+i) (x+i) (a+3)=1 := by
    unfold part95
    rw [Nat.gcd_eq_left (hu i hi),Nat.div_self (by omega)]
  have hs : tail95 y x (a+3)=1 := by
    unfold tail95
    rw [show part95 y x (a+3)=1 from part 0 (by decide),part 1 (by decide),part 2 (by decide)]
  rw [show a+2+1=a+3 by omega,hs,mul_one] at ht
  have hv := (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd he (a+2))
    (dvd_refl _)) (dvd_refl _)).trans ht
  have he0 : 0<edge96 x := Nat.gcd_pos_of_pos_left _ hx
  have hd0 : 0<y-x := by omega
  have hl := Nat.le_of_dvd (by positivity) hv
  have hb : (y-x)^3 < block95 y := by
    have hu := Nat.pow_lt_pow_left (by omega : y-x<y) (by decide : 3≠0)
    unfold block95
    nlinarith
  let L := h^(a+2)*(reducedStep96 x y m)^(a+3)
  change L < _
  rcases Nat.eq_zero_or_pos L with h0|h0
  · rw [h0]; positivity
  apply Nat.lt_of_mul_lt_mul_right (a:=(y-x)^3)
  calc
    _ < L * block95 y := Nat.mul_lt_mul_of_pos_left hb h0
    _ ≤ _ := hl.trans (by rw [pow_add,mul_assoc])

end Stage104
