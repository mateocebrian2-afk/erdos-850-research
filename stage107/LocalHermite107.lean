import Step106

/-! A second-order interpolation identity with a reduced denominator.
It records the overlap with each excess beyond a square for every odd
divisor, including prime powers. -/
namespace Stage107
open Stage95 Stage96 Stage98 Stage106
set_option maxHeartbeats 2100000

def coefficientHermite107 (i L r : ℕ) : ℤ :=
  if i=0 then 4*(r:ℤ)-15*L else if i=1 then r else 4*(r:ℤ)+15*L

private theorem removeHermite107 {a b d L r i : ℕ} (ha : 0<a)
    (hi : i≤2) (hd : d∣a) (ho : d.Coprime 2) (hc : r.Coprime L)
    (hx : ∃ J : ℤ, 2*(L:ℤ)*b=(a:ℤ)^2*(coefficientHermite107 i L r + a*J)) :
    d∣part95 b a 2 ↔ (d:ℤ)∣coefficientHermite107 i L r := by
  obtain ⟨J,hJ⟩ := hx
  let G := b.gcd (a^2)
  let e := b/G
  let v := a^2/G
  have hg : 0<G := Nat.gcd_pos_of_pos_right _ (by positivity)
  have he : e*G=b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hv : v*G=a^2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hdiv : a^2∣2*L*b := by
    have hu : (a:ℤ)^2∣2*(L:ℤ)*b := ⟨_,hJ⟩
    exact_mod_cast hu
  have he' : v∣2*L*e := Nat.dvd_of_mul_dvd_mul_right hg (by rw [mul_assoc,he,hv]; exact hdiv)
  have hv' : v∣2*L := (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_right he'
  obtain ⟨k,hk⟩ := hv'
  have hu : 2*L*b=a^2*(k*e) := by
    rw [hk,←he,←hv]
    ring
  have hh : (↑(k*e:ℕ):ℤ)=coefficientHermite107 i L r + a*J := by
    apply mul_left_cancel₀ (show (a:ℤ)^2≠0 by positivity)
    rw [←hJ]
    exact_mod_cast hu.symm
  have hcop : d.Coprime k := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpk
    have h2 : p.Coprime 2 := ho.of_dvd_left hpd
    have hL : p∣L := h2.dvd_of_dvd_mul_left (by rw [hk]; exact dvd_mul_of_dvd_right hpk _)
    have h1 : (p:ℤ)∣coefficientHermite107 i L r := by
      have hh' : (p:ℤ)∣(↑(k*e:ℕ):ℤ) := by exact_mod_cast dvd_mul_of_dvd_left hpk e
      rw [hh] at hh'
      exact (dvd_add_left (dvd_mul_of_dvd_left (Nat.cast_dvd_cast (hpd.trans hd)) J)).mp hh'
    have hL' := dvd_mul_of_dvd_right (Nat.cast_dvd_cast hL : (p:ℤ)∣(L:ℤ)) 15
    have h4 : (p:ℤ)∣4*(r:ℤ) := by
      unfold coefficientHermite107 at h1
      interval_cases i <;> norm_num at h1
      · simpa only [sub_add_cancel] using dvd_add h1 hL'
      · exact dvd_mul_of_dvd_right h1 _
      exact (dvd_add_left hL').mp h1
    have h4' : p∣4*r := by exact_mod_cast h4
    have hr : p∣r := (h2.pow_right 2).dvd_of_dvd_mul_left h4'
    have h := Nat.dvd_gcd hr hL
    rw [hc.gcd_eq_one] at h
    exact hp.not_dvd_one h
  have ht : (d:ℤ)∣(a:ℤ)*J := dvd_mul_of_dvd_left (Nat.cast_dvd_cast hd) J
  rw [←dvd_add_left ht,←hh,Int.natCast_dvd_natCast]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,hcop.dvd_of_dvd_mul_left⟩


theorem localHermite107 {x y L r i d : ℕ} (hx : 0<x) (hi : i≤2)
    (hc : r.Coprime L)
    (he : L*(2*(y+1)+3*(x+1)^5)=r*(block95 x)^2+L*(5*(x+1)^3))
    (hd : d∣x+i) (ho : d.Coprime 2) :
    d∣part95 (y+i) (x+i) 2 ↔ (d:ℤ)∣coefficientHermite107 i L r := by
  apply removeHermite107 (by omega) hi hd ho hc
  unfold block95 at he
  have he' : (L:ℤ)*(2*(y+1)+3*(x+1)^5)=r*((x:ℤ)*(x+1)*(x+2))^2+L*(5*((x:ℤ)+1)^3) := by
    exact_mod_cast he
  let J (a : ℤ) := -3*(L:ℤ)*a^2+a^3*r
  interval_cases i
  · let a : ℤ := x
    refine ⟨J a-15*L*a-25*L+6*a^2*r+13*a*r+12*r,?_⟩
    simp only [coefficientHermite107, if_true,J,a]
    push_cast
    linarith only [he']
  · let a : ℤ := (x:ℤ)+1
    refine ⟨J a+5*L-2*a*r,?_⟩
    norm_num [coefficientHermite107,J,a]
    linarith only [he']
  let a : ℤ := (x:ℤ)+2
  refine ⟨J a+15*L*a-25*L-6*a^2*r+13*a*r-12*r,?_⟩
  norm_num [coefficientHermite107,J,a]
  linarith only [he']

theorem normalizedHermite107 {x y T : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=T*block95 x) :
    ∃ L r : ℕ, 0<L ∧ 0<r ∧ r.Coprime L ∧ L∣block95 x ∧
      L*(T+3*(x+1)^2-2)=r*block95 x ∧
      L*(2*(y+1)+3*(x+1)^5)=r*(block95 x)^2+L*(5*(x+1)^3) := by
  let H := T+3*(x+1)^2-2
  let g := H.gcd (block95 x)
  let L := block95 x/g
  let r := H/g
  have ht' : 2*y=2*x+T*block95 x := by omega
  have hH : H+2=T+3*(x+1)^2 := Nat.sub_add_cancel (by nlinarith)
  have hp : 0<block95 x := by unfold block95; positivity
  have hh : 0<H := by nlinarith
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hh
  have hl : L*g=block95 x := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hr : r*g=H := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he : L*H=r*block95 x := by rw [←hr,←hl]; ring
  refine ⟨L,r,Nat.pos_of_mul_pos_right (b:=g) (by rwa [hl]),
    Nat.pos_of_mul_pos_right (b:=g) (by rwa [hr]),
    Nat.coprime_div_gcd_div_gcd hg,Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _),he,?_⟩
  have hm : 2*(y+1)+3*(x+1)^5 = H*block95 x+5*(x+1)^3 := by
    unfold block95 at ht' ⊢
    linarith only [ht',congrArg (· * (x*(x+1)*(x+2))) hH]
  rw [hm,mul_add,←mul_assoc,he]
  ring

end Stage107
