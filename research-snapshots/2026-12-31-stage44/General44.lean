import Correct44
import Adaptive44
import Mathlib.Data.ZMod.Units

namespace Erdos850.N44
set_option maxHeartbeats 1500000
theorem sieveCorrectFor {p q a b c d t u R S M : ℕ} {ps : Plan}
    (hm : 0<M) (hplan : valid M p q ps 1)
    (hp : p.Prime) (hq : q.Prime)
    (htu : u≤t) (hab : a.Coprime b) (hcd : c.Coprime d)
    (he8 : 8∣t-u) (heU : (t-u).Coprime u) (hRS : R.Coprime S)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u)
    (hs : b*S ≡ d*R [MOD M]) :
    sieve R S u ps = true := by
  let J := R*c+(M-1)*(S*a)
  let E := t-u
  have hj : J+S*a ≡ R*c [MOD M] := by
    unfold J
    rw [add_assoc, ←Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤M)]
    exact (Nat.ModEq.add_left (R*c) (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_right M (S*a)))).trans (by rw [add_zero])
  have hjp := primitiveJ hab hcd hRS hs hj
  have hg (n : ℕ) (hn : n∣M) : good R S u n (J%n) (E%n)=true := by
    have hR : n.gcd R ∣ M.gcd (R*S) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left n R).trans hn) ((Nat.gcd_dvd_right n R).trans (dvd_mul_right R S))
    have hS : n.gcd S ∣ M.gcd (R*S) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left n S).trans hn) ((Nat.gcd_dvd_right n S).trans (dvd_mul_left S R))
    have hJ1 := coprimeMod (hjp.of_dvd_right hR) (Nat.gcd_dvd_left n R)
    have hJ2 := coprimeMod (hjp.of_dvd_right hS) (Nat.gcd_dvd_left n S)
    have hEU : (E%n).Coprime (n.gcd u) := coprimeMod (heU.of_dvd_right (Nat.gcd_dvd_right n u)) (Nat.gcd_dvd_left n u)
    have hE8 : n.gcd 8 ∣ E%n :=
      ((Nat.mod_modEq E n).dvd_iff (Nat.gcd_dvd_left n 8)).mpr ((Nat.gcd_dvd_right n 8).trans he8)
    simp [good,hJ1.gcd_eq_one,hJ2.gcd_eq_one,hEU.gcd_eq_one,Nat.mod_eq_zero_of_dvd hE8]
  have hl (n l : ℕ) (hn : n∣M) (hlp : l.Prime) (h3 : 3<l)
      (hp' : l<p) (hq' : l<q) (hd : l-1∣n) :
      localOK (table R S u l) (J%n) (E%n)=true :=
    localOK_sound hp hq hlp h3 hp' hq' htu H1 H2 (hs.of_dvd (hd.trans hn))
      ((((Nat.mod_modEq J n).of_dvd hd).add_right (S*a)).trans (hj.of_dvd (hd.trans hn)))
      ((Nat.mod_modEq E n).of_dvd hd)
  have hw := walk_sound ps 1 (by decide) hplan hg hl
  simpa only [sieve,Nat.mod_one] using hw

/-- The projective chart admits a primitive representative: lift the unit
    v mod r to a unit mod m, then divide D by that unit. -/
theorem chartRepresentative {B D m : ℕ} (C : Chart B D m)
    (hco : B.Coprime D) :
    ∃ S : ℕ, S<m ∧ C.A.Coprime S ∧ S%C.r=C.z ∧
      B*S ≡ D*C.A [MOD m] := by
  have hr : 0<C.r := by have := C.hzlt; omega
  have hm : 0<m := C.hm.symm ▸ Nat.mul_pos C.hApos hr
  letI : NeZero m := ⟨hm.ne'⟩
  have hdr : C.r∣m := ⟨C.A,C.hm.trans (Nat.mul_comm _ _)⟩
  obtain ⟨U,hU⟩ := ZMod.unitsMap_surjective hdr (ZMod.unitOfCoprime C.v C.hvr)
  let w := ((U:ZMod m)).val
  have hw : w ≡ C.v [MOD C.r] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have h := congrArg (fun x : (ZMod C.r)ˣ => (x:ZMod C.r)) hU
    change ((ZMod.unitsMap hdr U : (ZMod C.r)ˣ):ZMod C.r) = ((ZMod.unitOfCoprime C.v C.hvr : (ZMod C.r)ˣ):ZMod C.r) at h
    rw [ZMod.unitsMap_val,ZMod.coe_unitOfCoprime] at h
    have E : ((w:ZMod m)) = (U:ZMod m) := ZMod.natCast_zmod_val _
    rw [←E,ZMod.cast_natCast hdr] at h
    exact h
  let S := ((↑(U⁻¹) : ZMod m)*(D:ZMod m)).val
  have hS : w*S ≡ D [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    dsimp [w,S]
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,←mul_assoc,Units.mul_inv,one_mul]
  have hAw : C.A*w ≡ B [MOD m] := by
    have H := hw.mul_left' C.A
    simpa only [←C.hm,←C.hB] using H
  have hprod : B*S ≡ D*C.A [MOD m] := by
    calc
      B*S ≡ C.A*w*S [MOD m] := hAw.symm.mul_right _
      _ = C.A*(w*S) := by ring
      _ ≡ C.A*D [MOD m] := hS.mul_left _
      _ = D*C.A := by ring
  have hprim : C.A.Coprime S := by
    apply Nat.coprime_of_dvd
    intro l hl hla hls
    have hlb : l∣B := by
      have hh := hAw.dvd_iff (hla.trans (show C.A∣m from ⟨C.r,C.hm⟩))
      exact hh.mp (dvd_mul_of_dvd_left hla _)
    have hld := (hS.dvd_iff (hla.trans (show C.A∣m from ⟨C.r,C.hm⟩))).mp
      (dvd_mul_of_dvd_right hls w)
    exact hl.coprime_iff_not_dvd.mp (hco.of_dvd_left hlb) hld
  have hz : C.v*S ≡ D [MOD C.r] := (hw.symm.mul_right S).trans (hS.of_dvd hdr)
  have he := Nat.ModEq.cancel_left_of_coprime C.hvr.symm.gcd_eq_one (hz.trans C.hz.symm)
  change S%C.r=C.z%C.r at he
  exact ⟨S,ZMod.val_lt _,hprim,he.trans (Nat.mod_eq_of_lt C.hzlt),hprod⟩

/-- Sound link from any bounded reduced slope to any valid adaptive
    local-prime plan. The lift does not require the auxiliary prime
    to exceed either exponent. -/
theorem chartSurvives {p q a b c d t u g B D m : ℕ} (C : Chart B D m)
    (ps : Plan) (hv : valid m p q ps 1)
    (hB : b=g*B) (hD : d=g*D) (hco : B.Coprime D)
    (hp : p.Prime) (hq : q.Prime) (htu : u≤t)
    (hab : a.Coprime b) (hcd : c.Coprime d)
    (he8 : 8∣t-u) (heU : (t-u).Coprime u)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u) :
    ∃ S : ℕ, S<m ∧ C.A.Coprime S ∧ S%C.r=C.z ∧ sieve C.A S u ps=true := by
  obtain ⟨S,hs,hprim,hz,hproj⟩ := chartRepresentative C hco
  have hm : 0<m := C.hm.symm ▸ Nat.mul_pos C.hApos (by have := C.hzlt; omega)
  have he : b*S ≡ d*C.A [MOD m] := by
    rw [hB,hD,mul_assoc,mul_assoc]
    exact hproj.mul_left g
  exact ⟨S,hs,hprim,hz,sieveCorrectFor hm hv hp hq htu hab hcd he8 heU hprim H1 H2 he⟩

end Erdos850.N44
#print axioms Erdos850.N44.sieveCorrectFor
#print axioms Erdos850.N44.chartRepresentative

#print axioms Erdos850.N44.chartSurvives
