import ScaleCommon97
import ScaleDual97

/-! Lift an endpoint rise modulo the square of the difference
and test the signed quotient at all simultaneous drops. -/
namespace Stage104
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1500000

def linear104 (s t d i : ℕ) : ℤ :=
  (s:ℤ)+2*t+((i:ℤ)-1)*(3*t*d)

def dropMod104 (x y : ℕ) := Nat.gcd (tail95 x y 1) (y-x)

private theorem numPart104 {x y i : ℕ} (hi : i=0 ∨ i=2) :
    part95 (y+i) (x+i) 1 ∣ tail95 y x 1 := by
  rcases hi with rfl|rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact dvd_mul_left _ _

/-- An exact quadratic correction uniform in both endpoint signs. -/
theorem signedLift104 {x y m i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    (part95 (y+i) (x+i) 1 : ℤ) ∣ linear104 s t (y-x) i + t*((y-x:ℕ):ℤ)^2 := by
  let t := reducedStep96 x y m
  let s := scale96 x y
  let u := upperScale97 x y
  have he : u+t=s+t*cross97 x y :=
    crossEq97 hxy (scaleEq96 hx hxy hm) (upperScaleEq97 hx hxy hm)
  have he' : (u:ℤ)+t=s+(t:ℤ)*cross97 x y := by exact_mod_cast he
  have hf : linear104 s t (y-x) i + t*((y-x:ℕ):ℤ)^2 =
      (u:ℤ)-3*t*(y+i:ℕ)*(x+(2-i):ℕ) := by
    unfold linear104
    unfold cross97 at he'
    rw [Nat.cast_sub hxy.le]
    push_cast at he'
    rcases hi with rfl|rfl <;> norm_num <;> linarith only [he']
  have hu : part95 (y+i) (x+i) 1 ∣ u :=
    dvd_mul_of_dvd_right (numPart104 hi) _
  have hb : part95 (y+i) (x+i) 1 ∣ y+i :=
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  dsimp only
  rw [hf]
  exact dvd_sub (Nat.cast_dvd_cast hu)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.cast_dvd_cast hb) _) _)

private theorem notSquare104 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hh : ¬y+i ∣ (x+i)^3) : ¬part95 (y+i) (x+i) 1 ∣ (y-x)^2 := by
  intro hd
  have hk := localCollapse95 (x:=y+i) (y:=x+i) (δ:=y-x) (by omega)
    (by omega) (Or.inr (by omega)) 2
  rw [Nat.gcd_eq_left hd] at hk
  have ha : part95 (y+i) (x+i) 3=1 :=
    Nat.eq_of_mul_eq_mul_right (partPos95 (by omega : 0<y+i) _ _) (hk.trans (one_mul _).symm)
  have hf := Nat.div_mul_cancel (Nat.gcd_dvd_left (y+i) ((x+i)^3))
  change part95 (y+i) (x+i) 3 * _ = _ at hf
  rw [ha,one_mul] at hf
  exact hh (hf ▸ Nat.gcd_dvd_right _ _)


/-- Division by any part of the numerator visible in the squared gap
gives a nonzero signed quotient in a prescribed residue at all losses. -/
theorem coupledLift104 {x y m i L : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2)
    (hh : ¬y+i ∣ (x+i)^3)
    (hn : L ∣ part95 (y+i) (x+i) 1) (hl : L ∣ (y-x)^2) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    ∃ v : ℤ, v≠0 ∧ L*v=linear104 s t (y-x) i ∧
      L*v ≡ 2*t [ZMOD (dropMod104 x y : ℤ)] ∧
      L*v.natAbs ≤ s+2*t+3*t*(y-x) := by
  let t := reducedStep96 x y m
  let s := scale96 x y
  let d := y-x
  let n := part95 (y+i) (x+i) 1
  let A := linear104 s t d i
  have ha : (n:ℤ) ∣ A+(t:ℤ)*d^2 := signedLift104 hx hxy hm hi
  have he : A≠0 := by
    intro h
    rw [h,zero_add] at ha
    have hc : n.Coprime t := Nat.Coprime.of_dvd_left
      (dvd_mul_of_dvd_right (numPart104 hi) _) (commonCoprime97 hx hxy hm)
    have hh' : n∣t*d^2 := by exact_mod_cast ha
    exact notSquare104 hx hxy hh (hc.dvd_of_dvd_mul_left hh')
  have hd : (L:ℤ)∣A := by
    have ht : (L:ℤ)∣(t:ℤ)*d^2 := by
      exact_mod_cast (dvd_mul_of_dvd_right hl t)
    have hu := (Nat.cast_dvd_cast hn : (L:ℤ)∣n).trans ha
    simpa using dvd_sub hu ht
  obtain ⟨v,hv⟩ := hd
  refine ⟨v,fun h => he (by rw [hv,h,mul_zero]),hv.symm,?_,?_⟩
  · rw [←hv]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have hs : dropMod104 x y ∣ s := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    have hd' : dropMod104 x y ∣ d := Nat.gcd_dvd_right _ _
    change (dropMod104 x y : ℤ) ∣ linear104 s t d i - 2*t
    rw [linear104,show (s:ℤ)+2*t+((i:ℤ)-1)*(3*t*d)-2*t=
      s+((i:ℤ)-1)*(3*t*d) by ring]
    exact dvd_add (Nat.cast_dvd_cast hs)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.cast_dvd_cast hd') _) _)
  · change L*v.natAbs ≤ s+2*t+3*t*d
    rw [←Int.natAbs_natCast L,←Int.natAbs_mul,←hv]
    have hu : A.natAbs ≤ s+2*t+3*t*d := by
      have hn0 : (0:ℤ) ≤ 3*(t:ℤ)*d := by positivity
      have hn1 : ((3*t*d:ℕ):ℤ)=3*(t:ℤ)*d := by simp only [Nat.cast_mul,Nat.cast_ofNat]
      unfold A linear104
      rcases hi with rfl|rfl <;> norm_num <;> omega
    exact hu


private theorem divGap104 {x y i p k : ℕ} (hx : 0<x) (hxy : x<y)
    (hp : p.Prime) (ha : k ≤ (x+i).factorization p) (hb : k ≤ (y+i).factorization p) :
    p^k ∣ y-x := by
  rw [show y-x=y+i-(x+i) by omega]
  exact Nat.dvd_sub ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hb)
    ((hp.pow_dvd_iff_le_factorization (by omega)).mpr ha)

private theorem divPart104 {a b k p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime)
    (hk : k + b.factorization p ≤ a.factorization p) : p^k ∣ part95 a b 1 := by
  apply (hp.pow_dvd_iff_le_factorization (partPos95 ha _ _).ne').mpr
  rw [part95,pow_one,Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd ha.ne' hb.ne',Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

/-- The loss modulus includes every center drop, with its exact
multiplicity truncated at the upper multiplicity. -/
theorem centerDrop104 {x y q : ℕ} (hq : q.Prime)
    (hd : (y+1).factorization q < (x+1).factorization q) :
    q^(min ((x+1).factorization q - (y+1).factorization q) ((y+1).factorization q)) ∣
      dropMod104 x y := by
  let k := min ((x+1).factorization q - (y+1).factorization q) ((y+1).factorization q)
  have he : q^k ∣ part95 (x+1) (y+1) 1 :=
    divPart104 (by omega) (by omega) hq (by unfold k; omega)
  apply Nat.dvd_gcd
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he _) _
  have hx := (hq.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mpr
    (show k≤(x+1).factorization q by unfold k; omega)
  have hy := (hq.pow_dvd_iff_le_factorization (by omega : y+1≠0)).mpr
    (show k≤(y+1).factorization q by unfold k; omega)
  rw [show y-x=y+1-(x+1) by omega]
  exact Nat.dvd_sub hy hx


/-- The nonzero cofactor is constrained simultaneously at the rising
prime beyond the cube and at every drop visible in one power of the gap. -/
theorem highLift104 {x y m i p : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2) (hp : p.Prime)
    (hr : 3*(x+i).factorization p < (y+i).factorization p) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    let P := p^((x+i).factorization p)
    let e := (y+i).factorization p - 3*(x+i).factorization p
    ∃ v : ℤ, v≠0 ∧ (P:ℤ)^2*v=linear104 s t (y-x) i ∧
      (P:ℤ)^2*v ≡ 2*t [ZMOD (dropMod104 x y : ℤ)] ∧
      v ≡ -(t:ℤ)*(((y-x)/P:ℕ):ℤ)^2 [ZMOD (p:ℤ)^e] ∧
      P^2*v.natAbs ≤ s+2*t+3*t*(y-x) := by
  let t := reducedStep96 x y m
  let P := p^((x+i).factorization p)
  let e := (y+i).factorization p - 3*(x+i).factorization p
  have hp0 : 0 < P := pow_pos hp.pos _
  have hd : P ∣ y-x := divGap104 hx hxy hp (i:=i) le_rfl (by omega)
  have he : P^2*p^e ∣ part95 (y+i) (x+i) 1 := by
    unfold P
    rw [←pow_mul,←pow_add]
    exact divPart104 (by omega) (by omega) hp (by unfold e; omega)
  have hn := (dvd_mul_right _ _).trans he
  have hh : ¬y+i ∣ (x+i)^3 := by
    intro h
    have hu := (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr h p
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hu
    omega
  obtain ⟨v,hv,hv',hc,hb⟩ :=
    coupledLift104 hx hxy hm hi hh hn (pow_dvd_pow_of_dvd hd 2)
  rw [Nat.cast_pow] at hv' hc
  refine ⟨v,hv,hv',hc,?_,hb⟩
  have hk := (Nat.cast_dvd_cast he : ((P^2*p^e:ℕ):ℤ) ∣ (part95 (y+i) (x+i) 1 : ℤ)).trans
    (signedLift104 hx hxy hm hi)
  rw [Nat.cast_mul,Nat.cast_pow P,Nat.cast_pow p e,←hv'] at hk
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  apply (Int.mul_dvd_mul_iff_left (by positivity : (P:ℤ)^2≠0)).mp
  have hf : (P:ℤ)*(((y-x)/P:ℕ):ℤ) = ((y-x:ℕ):ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  rw [show (P:ℤ)^2*(v - -(t:ℤ)*(((y-x)/P:ℕ):ℤ)^2) =
      (P:ℤ)^2*v+t*((P:ℤ)*(((y-x)/P:ℕ):ℤ))^2 by ring,hf]
  exact hk


def centerExponent104 (x y q : ℕ) :=
  min ((x+1).factorization q - (y+1).factorization q) ((y+1).factorization q)

/-- A signed small integer must pass two square tests with the same
scale. The arguments of the two squares can be relaxed independently. -/
theorem highDrop104 {x y m i p q : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2) (hp : p.Prime)
    (hr : 3*(x+i).factorization p < (y+i).factorization p)
    (hq : q.Prime) (hd : (y+1).factorization q < (x+1).factorization q) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    let P := p^((x+i).factorization p)
    let e := (y+i).factorization p - 3*(x+i).factorization p
    ∃ v : ℤ, v≠0 ∧ (P:ℤ)^2*v=linear104 s t (y-x) i ∧
      (P:ℤ)^2*v ≡ 2*t [ZMOD (q:ℤ)^centerExponent104 x y q] ∧
      v ≡ -(t:ℤ)*(((y-x)/P:ℕ):ℤ)^2 [ZMOD (p:ℤ)^e] ∧
      P^2*v.natAbs ≤ s+2*t+3*t*(y-x) := by
  obtain ⟨v,hv,he,hc,hu,hb⟩ := highLift104 hx hxy hm hi hp hr
  have hh : (q:ℤ)^centerExponent104 x y q ∣ (dropMod104 x y:ℤ) := by
    rw [←Nat.cast_pow]
    exact Nat.cast_dvd_cast (centerDrop104 hq hd)
  exact ⟨v,hv,he,Int.ModEq.of_dvd hh hc,hu,hb⟩

/-- A lower bound from ruling out small common signed cofactors.
The rejection hypothesis depends only on the two powers and the step. -/
theorem liftBound104 {x y m i p q B : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2) (hp : p.Prime)
    (hr : 3*(x+i).factorization p < (y+i).factorization p)
    (hq : q.Prime) (hd : (y+1).factorization q < (x+1).factorization q)
    (reject : ∀ a b v : ℤ, v≠0 → v.natAbs < B →
      a^2*v ≡ 2*(reducedStep96 x y m:ℤ) [ZMOD (q:ℤ)^centerExponent104 x y q] →
      ¬ v ≡ -(reducedStep96 x y m:ℤ)*b^2
        [ZMOD (p:ℤ)^((y+i).factorization p - 3*(x+i).factorization p)]) :
    (p^((x+i).factorization p))^2*B ≤
      scale96 x y+2*reducedStep96 x y m+3*reducedStep96 x y m*(y-x) := by
  obtain ⟨v,hv,_,hc,hu,hb⟩ := highDrop104 hx hxy hm hi hp hr hq hd
  have hh : B≤v.natAbs := by
    by_contra! h
    exact reject _ _ v hv h hc hu
  exact (Nat.mul_le_mul_left _ hh).trans hb

end Stage104
