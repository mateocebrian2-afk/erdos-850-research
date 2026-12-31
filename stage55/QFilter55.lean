import Direct55
namespace Stage55
open Stage51 Stage52 Stage54
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem determinantDiv55 (A S a b C d J l : Nat)
    (hAS : A.Coprime S) (hle : a*d≤b*C)
    (hrel : b*S%l=d*A%l) (hJ : (J+S*a)%l=A*C%l)
    (hj : J%l=0) : l∣b*C-a*d := by
  have Hrel := congrArg (fun n : Nat => (n:Int)) hrel
  change ((b*S%l:Nat):Int)=((d*A%l:Nat):Int) at Hrel
  simp only [Int.natCast_emod,Int.natCast_mul] at Hrel
  have HJ := congrArg (fun n : Nat => (n:Int)) hJ
  change (((J+S*a)%l:Nat):Int)=((A*C%l:Nat):Int) at HJ
  simp only [Int.natCast_emod,Int.natCast_add,Int.natCast_mul] at HJ
  obtain ⟨U,hU⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp Hrel)
  obtain ⟨V,hV⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp HJ)
  obtain ⟨W,hW⟩ := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hj)
  obtain ⟨x,y,hbez⟩ := bezout54 A S
  rw [hAS.gcd_eq_one] at hbez
  obtain ⟨K,hK⟩ := Stage50.determinantDiv A S b d a C J l U V W x y hbez hU hV hW
  apply Int.natCast_dvd_natCast.mp
  refine ⟨K,?_⟩
  rw [Int.ofNat_sub hle,Int.natCast_mul,Int.natCast_mul]
  exact hK

/-- The extra determinant test qOK is a consequence of the actual equations
    and the previously established divisor 2(bC−ad)∣q−1. -/
theorem qOKFromEquations55 (p q a b C d t n J l : Nat) (c : Case)
    (hp : p.Prime) (hq : q.Prime) (hlp : l<p) (hlq : l<q)
    (hl : 3<l) (hpl : l.Prime) (htu : c.u≤t)
    (hleft : 2^a*p^b+1=3*q) (hright : 2^C*p^d+1=3^t*q^c.u)
    (hAS : c.A.Coprime c.S) (hle : a*d≤b*C)
    (hdet : 2*(b*C-a*d)∣q-1)
    (hrel : b*c.S%n=d*c.A%n)
    (hJ : (J+c.S*a)%n=c.A*C%n) :
    qOK c n (J%n) ((t-c.u)%n) l=true := by
  let L := l-1
  by_cases hn : l∣n
  · by_cases hL : L∣n
    · by_cases hj : (J%n)%l=0
      · letI : Fact l.Prime := ⟨hpl⟩
        have hrel' := congrReduce55 hn hrel
        have hJ' := congrReduce55 hn hJ
        have hj' : J%l=0 := by rwa [Nat.mod_mod_of_dvd _ hn] at hj
        have hd := determinantDiv55 c.A c.S a b C d J l hAS hle hrel' hJ' hj'
        have hq1 : l∣q-1 := hd.trans ((Nat.dvd_mul_left _ 2).trans hdet)
        have hqmod : q%l=1 := by
          have H := (Nat.modEq_zero_iff_dvd.mpr hq1).add_right 1
          rw [Nat.sub_add_cancel (by omega : 1≤q),zero_add] at H
          simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<l)] using H
        have hqc : (q:ZMod l)=1 :=
          by simpa using (ZMod.natCast_eq_natCast_iff q 1 l).mpr (by simp [Nat.ModEq,hqmod,Nat.mod_eq_of_lt (by omega : 1<l)])
        let W := localWitnessFromEquations55 p q a b C d t c n J l hp hq hl hlp hlq htu hleft hright hL hrel hJ
        have h2 : (2:ZMod l)≠0 := natUnit55 (x:=2) (by decide) (by omega)
        have h3 : (3:ZMod l)≠0 := natUnit55 (x:=3) (by decide) hl
        have hx : W.x=(2:ZMod l) := by
          have H := congrArg (fun n:Nat => (n:ZMod l)) hleft
          simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,hqc,mul_one] at H
          change (2:ZMod l)^a*(p:ZMod l)^b+1=3 at H
          change (2:ZMod l)^a*(p:ZMod l)^b=2
          linear_combination H
        have hy : W.y=(3:ZMod l)^t-1 := by
          have H := congrArg (fun n:Nat => (n:ZMod l)) hright
          simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,hqc,one_pow,mul_one] at H
          change (2:ZMod l)^C*(p:ZMod l)^d+1=(3:ZMod l)^t at H
          change (2:ZMod l)^C*(p:ZMod l)^d=(3:ZMod l)^t-1
          linear_combination H
        let yN := (mpow l 3 (((t-c.u)%n+c.u)%L)+l-1)%l
        have hyc : (yN:ZMod l)=W.y := by
          unfold yN
          rw [ZMod.natCast_mod,Nat.cast_sub (by omega : 1≤mpow l 3 (((t-c.u)%n+c.u)%L)+l)]
          simp only [mpowCorrect,Nat.cast_add,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_self,add_zero,hy]
          rw [show (((t-c.u)%n+c.u)%L)=t%L by
            rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hL,←Nat.add_mod,Nat.sub_add_cancel htu]]
          rw [powPeriodZ55 _ h3]
        have hyne : yN≠0 := by intro h; rw [h,Nat.cast_zero] at hyc; exact W.hy hyc.symm
        have heqZ : (mpow l yN (c.A%L):ZMod l)=
            (mpow l 2 (((J%n)+c.S)%L):ZMod l) := by
          simp only [mpowCorrect,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,hyc]
          rw [powPeriodZ55 _ W.hy,powPeriodZ55 _ h2]
          have H := W.slope
          rw [hx,←pow_add] at H
          have H' : (J%n+c.S)%L=(J%L+c.S)%L := by
            rw [Nat.add_mod (J%n) c.S,Nat.mod_mod_of_dvd _ hL,←Nat.add_mod,Nat.mod_add_mod]
          rw [←powPeriodZ55 _ h2 (J%n+c.S),H',powPeriodZ55 _ h2]
          exact H
        have heqN : mpow l yN (c.A%L)=mpow l 2 (((J%n)+c.S)%L) := by
          have hleft := Nat.mod_lt (yN^(c.A%L)) (by omega : 0<l)
          have hright := Nat.mod_lt (2^(((J%n)+c.S)%L)) (by omega : 0<l)
          rw [←mpowCorrect] at hleft hright
          have H := congrArg ZMod.val heqZ
          simpa only [ZMod.val_natCast_of_lt hleft,ZMod.val_natCast_of_lt hright] using H
        unfold qOK
        change (n%l !=0 || n%L !=0 || (J%n)%l !=0 ||
          (yN !=0 && mpow l yN (c.A%L)==mpow l 2 (((J%n)+c.S)%L)))=true
        simp [Nat.mod_eq_zero_of_dvd hn,Nat.mod_eq_zero_of_dvd hL,hj,hyne,heqN]
      · simp [qOK,hj]
    · have hL' : n%(l-1)≠0 := mt Nat.dvd_of_mod_eq_zero hL
      simp [qOK,hL']
  · have hn' : n%l≠0 := mt Nat.dvd_of_mod_eq_zero hn
    simp [qOK,hn']

theorem qAllFromEquations55 (p q a b C d t n J : Nat) (c : Case)
    (hp : p.Prime) (hq : q.Prime) (hpmin : 29<p) (hqmin : 29<q) (htu : c.u≤t)
    (hleft : 2^a*p^b+1=3*q) (hright : 2^C*p^d+1=3^t*q^c.u)
    (hAS : c.A.Coprime c.S) (hle : a*d≤b*C) (hdet : 2*(b*C-a*d)∣q-1)
    (hrel : b*c.S%n=d*c.A%n) (hJ : (J+c.S*a)%n=c.A*C%n) :
    qAll c n (J%n) ((t-c.u)%n)=true := by
  unfold qAll
  apply List.all_eq_true.mpr
  intro l hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with h|h|h|h|h|h|h|h <;> subst l <;>
    exact qOKFromEquations55 p q a b C d t n J _ c hp hq (by omega) (by omega) (by decide) (by decide) htu hleft hright hAS hle hdet hrel hJ

end Stage55
#print axioms Stage55.determinantDiv55
#print axioms Stage55.qOKFromEquations55
#print axioms Stage55.qAllFromEquations55
