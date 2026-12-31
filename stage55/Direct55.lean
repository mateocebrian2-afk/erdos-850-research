import Small55
namespace Stage55
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Direct orbit completeness: the underlying integer exponents put X
    in the enumerated class of G-th powers. -/
theorem directFromLocal55 (l root a b p j e : Nat) [Fact l.Prime]
    (c : Case) (hl : 3<l) (hg : (root:ZMod l)≠0)
    (ho : orderOf (root:ZMod l)=l-1)
    (hc : validCase c=true)
    (hp : (p:ZMod l)≠0)
    (hb : Nat.gcd c.A (l-1)∣b)
    (hJ : (c.S*a+j)%(Nat.gcd c.A (l-1))=0)
    (W : LocalWitness55 l c j e)
    (hX : W.x=(2:ZMod l)^a*(p:ZMod l)^b) :
    directOK c (makeDirect c l root) j e=true := by
  let L := l-1
  let G := Nat.gcd c.A L
  let N := L/G
  let T := makeDirect c l root
  let g : ZMod l := root
  have hL : 0<L := by dsimp [L]; omega
  have hG : 0<G := Nat.gcd_pos_of_pos_right _ hL
  have hGL : G∣L := Nat.gcd_dvd_right _ _
  have hGN : G*N=L := by dsimp [N]; rw [Nat.mul_comm]; exact Nat.div_mul_cancel hGL
  have hN : 0<N := Nat.div_pos (Nat.le_of_dvd hL hGL) hG
  have h2 : (2:ZMod l)≠0 := natUnit55 (x:=2) (by decide) (by omega)
  have h3 : (3:ZMod l)≠0 := natUnit55 (x:=3) (by decide) hl
  have hInv : (c.S*(c.invA%G))%G=1%G := by
    unfold validCase at hc
    simp only [Bool.and_eq_true,beq_iff_eq] at hc
    rw [Nat.mul_mod_mod]
    exact inverseOnGcd c.A c.S c.invA L (by simpa [Nat.mul_comm] using hc.2)
  let a0 := (G-((j%G)*(c.invA%G))%G)%G
  have ha0 : a%G=a0 := inverseClass c.S (c.invA%G) j a G hG hInv hJ
  let z : ZMod l := (2:ZMod l)^(a/G)*(p:ZMod l)^(b/G)
  have hz : z≠0 := mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hp)
  obtain ⟨i0,hi0,hzi⟩ := rootSurjective55 l root hg ho z hz
  let i := i0%N
  have hi : i<N := Nat.mod_lt _ hN
  have hpow : g^(G*i)=g^(G*i0) := by
    apply (rootPowEq55 hg ho _ _).mpr
    change (G*(i0%N))%L=(G*i0)%L
    rw [←hGN,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]
  have hX' : W.x=(2:ZMod l)^a0*z^G := by
    calc
      W.x = (2:ZMod l)^a*(p:ZMod l)^b := hX
      _ = (2:ZMod l)^(a%G+G*(a/G))*(p:ZMod l)^((b/G)*G) := by
        rw [Nat.mod_add_div,Nat.div_mul_cancel hb]
      _ = (2:ZMod l)^a0*z^G := by
        rw [pow_add,Nat.mul_comm G (a/G),pow_mul,pow_mul,ha0]
        simp only [z,mul_pow]
        ring
  let xN := mpow l 2 a0 * mpow l T.step i % l
  let yN := (mpow l 3 (e%L)*mpow l (xN+1) c.u+l-1)%l
  have hxc : (xN:ZMod l)=W.x := by
    unfold xN
    change ((mpow l 2 a0 * mpow l (mpow l root G) i % l : Nat):ZMod l)=W.x
    simp only [mpowCorrect,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    calc
      (2:ZMod l)^a0*(g^G)^i = (2:ZMod l)^a0*g^(G*i) := by rw [pow_mul]
      _ = (2:ZMod l)^a0*g^(G*i0) := by rw [hpow]
      _ = (2:ZMod l)^a0*z^G := by rw [Nat.mul_comm G i0,pow_mul,hzi]
      _ = W.x := hX'.symm
  have hyc : (yN:ZMod l)=W.y := by
    unfold yN
    rw [ZMod.natCast_mod,Nat.cast_sub (by omega : 1≤mpow l 3 (e%L)*mpow l (xN+1) c.u+l)]
    simp only [mpowCorrect,Nat.cast_add,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_self,add_zero,hxc]
    rw [powPeriodZ55 _ h3,←W.link]
    ring
  have hxneq : xN≠l-1 := by
    intro he
    rw [he,Nat.cast_sub (by omega : 1≤l),ZMod.natCast_self,Nat.cast_one] at hxc
    apply W.hx1
    rw [←hxc]
    ring
  have hyneq : yN≠0 := by
    intro he
    rw [he,Nat.cast_zero] at hyc
    exact W.hy hyc.symm
  have hEqZ : (mpow l yN (c.A%L):ZMod l) =
      (mpow l 2 (j%L)*mpow l xN (c.S%L)%l:Nat) := by
    simp only [mpowCorrect,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hyc,hxc]
    rw [powPeriodZ55 _ W.hy,powPeriodZ55 _ h2,powPeriodZ55 _ W.hx,W.slope]
  have hEqN : mpow l yN (c.A%L)=mpow l 2 (j%L)*mpow l xN (c.S%L)%l := by
    have hlft : mpow l yN (c.A%L)<l := by rw [mpowCorrect];exact Nat.mod_lt _ (by omega)
    have hrgt : mpow l 2 (j%L)*mpow l xN (c.S%L)%l<l := Nat.mod_lt _ (by omega)
    have H := congrArg ZMod.val hEqZ
    simpa only [ZMod.val_natCast_of_lt hlft,ZMod.val_natCast_of_lt hrgt] using H
  apply directOrbitWitness c T j e i hi
  change (xN != l-1 && yN != 0 && mpow l yN (c.A%L) == mpow l 2 (j%L)*mpow l xN (c.S%L)%l)=true
  simp [hxneq,hyneq,hEqN]

end Stage55
#print axioms Stage55.directFromLocal55
