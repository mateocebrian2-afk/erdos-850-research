import InverseLifts61
import InverseBound61
import PrimitiveRough61
namespace Stage61
open Stage61
set_option maxHeartbeats 0

/-- All conditions on the normalized determinant are explicit; the
    two q-adic digits follow from the original integer equations. -/
theorem inverseQOriginal61 (p q a b c d t u B D J : Nat)
    (hp : 5≤p) (hb : 6≤b) (hq : p^b<q)
    (ht : t<2*p) (htu : 2*u<t) (hu3 : 3≤u)
    (hB : 2∣B) (hDodd : D%2=1) (hDle : D≤d)
    (hJ : J+c*B=a*D) (hrel : d*B=b*D)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    ∃ Q L : Int, (2:Int)^J=(q:Int)*Q-1 ∧ Q%(q:Int)=3*(D:Int) ∧
      2*Q-6*(D:Int)+9*(D:Int)*((D:Int)-1)*(q:Int)=(q:Int)^2*L := by
  let Z : Int := 2^J
  let X : Int := 2^a*(p:Int)^b
  let Y : Int := 2^c*(p:Int)^d
  let W : Int := 3^t
  have hxi : X=3*(q:Int)-1 := by
    have H := congrArg Int.ofNat hx
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at H
    change X+1=3*(q:Int) at H
    omega
  have hyi : Y=W*(q:Int)^u-1 := by
    have H := congrArg Int.ofNat hy
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at H
    change Y+1=W*(q:Int)^u at H
    omega
  have he : Z*Y^B=X^D := inverseMixedIdentity61 (p:Int) a b c d B D J hJ hrel
  obtain ⟨T,hT⟩ := inverseQRelation61 (q:Int) Z W X Y B D u hB hDodd hxi hyi he
  let T3 := (q:Int)^(u-3)*T
  have hT3 : Z+(1-3*(q:Int))^D=(q:Int)^3*T3 := by
    rw [hT,show u=3+(u-3) by omega,powAdd61]
    dsimp [T3]
    rw [Int.mul_assoc]
  obtain ⟨K,hK⟩ := firstExpansion61 (-(3*(q:Int))) D
  have hK' : (1-3*(q:Int))^D=1-3*(D:Int)*(q:Int)+9*(q:Int)^2*K := by
    have H : 1-3*(q:Int)=1+(-(3*(q:Int))) := by omega
    rw [H,hK];grind
  let Q : Int := (q:Int)^2*T3+3*(D:Int)-9*(q:Int)*K
  have hZ : Z=(q:Int)*Q-1 := by
    rw [hK'] at hT3
    dsimp [Q]
    grind
  have hq0 : (q:Int)≠0 := by omega
  have hT3' : Z+(1-(q:Int)*3)^D=(q:Int)^3*T3 := by rw [Int.mul_comm (q:Int) 3];exact hT3
  have hT2 : Z+(1-(q:Int)*3)^D=(q:Int)^2*((q:Int)*T3) := by
    rw [hT3',Int.pow_succ,Int.mul_assoc]
  obtain ⟨R,hR⟩ := inverseQFirst61 (q:Int) Z Q 3 ((q:Int)*T3) D hq0 hZ hT2
  obtain ⟨L,hL⟩ := inverseQSecond61 (q:Int) Z Q 3 T3 D hq0 hZ hT3'
  have hsmall := normalizedDsmall61 p q b c d t u D hp hb hq ht htu hy hDle
  have hsmallI : 3*(D:Int)<(q:Int) := by omega
  refine ⟨Q,L,hZ, recoverD61 (q:Int) Q (D:Int) R (by grind) (by omega) hsmallI,?_⟩
  grind

/-- In the inverse orientation d>(u+2)b≥5b. This supplies every
    p-power used below. The divisibility of C−1 follows from the actual
    equations, not from an extra p-adic hypothesis. -/
theorem inversePOriginal61 (p q a b c d t u : Nat)
    (hp : 0<p) (htu : u≤t) (hdb : 3*b≤d)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    ∃ Q R L : Int, (3:Int)^(t-u)=1+(p:Int)^b*Q ∧
      Q+(u:Int)*2^a=(p:Int)^b*R ∧
      2*Q+2*(u:Int)*2^a-(u:Int)*((u:Int)+1)*(2:Int)^(2*a)*(p:Int)^b=(p:Int)^(2*b)*L := by
  let P : Int := (p:Int)^b
  let H : Int := (p:Int)^(d-b)
  let U : Int := 2^a
  let V : Int := 2^c
  let C : Int := 3^(t-u)
  let A : Int := (p:Int)^(d-3*b)
  have hnat : 3^(t-u)*(2^a*p^b+1)^u=2^c*p^d+1 := by
    rw [hx,Nat.mul_pow,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel htu,hy]
  have hN := congrArg Int.ofNat hnat
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at hN
  have hPV : P*H*V=(2:Int)^c*(p:Int)^d := by
    dsimp [P,H,V]
    rw [←powAdd61,show b+(d-b)=d by omega,Int.mul_comm]
  change C*(U*P+1)^u=(2:Int)^c*(p:Int)^d+1 at hN
  have hh : P*H*V+1=C*(1+P*U)^u := by
    rw [hPV,←hN,Int.add_comm 1,Int.mul_comm P U]
  have hP : P≠0 := by
    dsimp [P]
    have hpi : (0:Int)<p := by omega
    exact Int.ne_of_gt (Int.pow_pos hpi)
  have hH : H=P^2*A := by
    dsimp [H,P,A]
    rw [←powMul61,←powAdd61,show b*2+(d-3*b)=d-b by omega]
  have hH' : H=P*(P*A) := by grind
  obtain ⟨K,hK⟩ := firstExpansion61 (P*U) u
  let Q : Int := H*V-C*((u:Int)*U+P*U^2*K)
  have hC : C=1+P*Q := by
    rw [hK] at hh
    dsimp [Q]
    grind
  obtain ⟨R,hR⟩ := inversePFirst61 P H U C V Q (P*A) u hP hC hH' hh
  obtain ⟨L,hL⟩ := inversePSecond61 P H U C V Q A u hP hC hH hh
  refine ⟨Q,R,L,hC,hR,?_⟩
  dsimp [P,U] at hL
  rw [←powMul61,←powMul61,Nat.mul_comm a 2,Nat.mul_comm b 2] at hL
  exact hL

#print axioms Stage61.inverseQOriginal61
#print axioms Stage61.inversePOriginal61
end Stage61
