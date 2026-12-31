import QFilter55
import Dyadic54
namespace Stage55
open Stage51 Stage52 Stage54
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Precisely the arithmetic consequences of Baja23.basic, primitive_first,
    puenteFuerte23 and Descenso23 used by the local checker.  Keeping these
    named hypotheses separate exposes the boundary of the archived proof. -/
structure Input55 where
  p : Nat
  q : Nat
  a : Nat
  b : Nat
  C : Nat
  d : Nat
  t : Nat
  u : Nat
  B : Nat
  D : Nat
  g : Nat
  hp : p.Prime
  hq : q.Prime
  pmin : 100000000<p
  qbound : p<q
  ha : 5≤a
  aodd : a%2=1
  cLarge : a+3≤C
  b6 : 6∣b
  bpos : 0<b
  dpos : 0<d
  db : d<b
  uSmall : u=5 ∨ u=7
  tu : u≤t
  copAB : a.Coprime b
  copCD : C.Coprime d
  copTU : t.Coprime u
  dyadic : 2^(a-2)∣t-u
  detPos : a*d≤b*C
  detDiv : 2*(b*C-a*d)∣q-1
  bFactor : B*g=b
  dFactor : D*g=d
  norm6 : 6∣B
  normCop : B.Coprime D
  eqLeft : 2^a*p^b+1=3*q
  eqRight : 2^C*p^d+1=3^t*q^u

def E55 (s : Input55) : Nat := s.t-s.u
def J55 (s : Input55) (c : Case) (M : Nat) : Nat := detRep55 c.A c.S s.a s.C M

def CaseAligned55 (s : Input55) (c : Case) (M : Nat) : Prop :=
  validCase c=true ∧ Normalized54 s.B s.D s.u (c.u,M,c.A,c.S%(M/c.A))

theorem inputOdd55 (s : Input55) : s.p%2=1 :=
  Nat.odd_iff.mp (s.hp.odd_of_ne_two (by have := s.pmin;omega))

theorem inputBinary55 (s : Input55) : (3^E55 s*(2^s.a+1)^s.u)%2^(s.a+3)=1 := by
  apply binaryRule55 s.p s.a s.b s.C s.d (E55 s) s.u (inputOdd55 s)
    ((by decide : 2∣6).trans s.b6) s.cLarge
  exact equationLink55 s.p s.q s.a s.b s.C s.d s.t s.u s.tu s.eqLeft s.eqRight

theorem alignedU55 (s : Input55) (c : Case) (M : Nat) (h : CaseAligned55 s c M) : c.u=s.u := h.2.1
theorem alignedM55 (s : Input55) (c : Case) (M : Nat) (h : CaseAligned55 s c M) : 0<M := h.2.2.1
theorem alignedA55 (s : Input55) (c : Case) (M : Nat) (h : CaseAligned55 s c M) : c.A=Nat.gcd s.B M := h.2.2.2.1

theorem alignedAS55 (s : Input55) (c : Case) (M : Nat) (h : CaseAligned55 s c M) : c.A.Coprime c.S := by
  have H := h.1
  unfold validCase at H
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at H
  exact (show c.S.Coprime c.A from H.1.2).symm

theorem alignedAB55 (s : Input55) (c : Case) (M : Nat) (h : CaseAligned55 s c M) : c.A∣s.B := by
  rw [alignedA55 s c M h]
  exact Nat.gcd_dvd_left _ _

theorem alignedAb55 (s : Input55) (c : Case) (M : Nat) (h : CaseAligned55 s c M) : c.A∣s.b := by
  rw [←s.bFactor]
  exact (alignedAB55 s c M h).trans (Nat.dvd_mul_right _ _)

theorem alignedRel55 (s : Input55) (c : Case) (M : Nat) (h : CaseAligned55 s c M) :
    s.b*c.S%M=s.d*c.A%M := by
  have hAB := alignedAB55 s c M h
  have hAM : c.A∣M := by rw [alignedA55 s c M h];exact Nat.gcd_dvd_right _ _
  have hn := h.2
  have hz : c.S%(M/c.A)<M/c.A := hn.2.2.2.1
  have hrel : (s.B/c.A*(c.S%(M/c.A)))%(M/c.A)=s.D%(M/c.A) := hn.2.2.2.2
  have H := normalizedRepRel54 s.B s.D M c.A (c.S%(M/c.A)) c.S hAB hAM hz rfl hrel
  have H' := congrMul55 M (s.B*c.S) (s.D*c.A) s.g H
  simpa only [Nat.mul_right_comm s.B c.S s.g,Nat.mul_right_comm s.D c.A s.g,s.bFactor,s.dFactor] using H'

theorem inputReqDiv55 (s : Input55) (c : Case) (M : Nat) (h : CaseAligned55 s c M) :
    req54 c.A∣E55 s := by
  have hB : s.B∣s.b := by rw [←s.bFactor];exact Nat.dvd_mul_right _ _
  exact reqDiv54 c.A s.B s.a (E55 s) s.ha s.aodd (s.copAB.of_dvd_right hB).gcd_eq_one
    (alignedAB55 s c M h) s.dyadic

theorem inputReq8_55 (s : Input55) : 8∣E55 s := eightDiv55 s.a (E55 s) s.ha s.dyadic

theorem gcdPart55 (M n : Nat) (hn : n∣M) (hpart : M.gcd 4096∣64) :
    n.gcd 4096∣64 :=
  (Nat.dvd_gcd ((Nat.gcd_dvd_left n 4096).trans hn) (Nat.gcd_dvd_right n 4096)).trans hpart

theorem levelGood55 (s : Input55) (c : Case) (M n req : Nat)
    (h : CaseAligned55 s c M) (hn : n∣M) (hpart : M.gcd 4096∣64) (hreq : req∣E55 s) :
    good c n (J55 s c M%n) (E55 s%n) req=true := by
  have hu := alignedU55 s c M h
  apply goodFromArithmetic55 c s.b s.d s.a s.C (E55 s) (J55 s c M%n) n req
    (alignedAS55 s c M h) s.copAB s.copCD
    (congrReduce55 hn (alignedRel55 s c M h))
    (detRepCong55 c.A c.S s.a s.C M n (alignedM55 s c M h) hn)
  · rw [hu]; exact gcdESub55 s.t s.u s.tu s.copTU
  · exact hreq
  · exact gcdPart55 M n hn hpart
  · exact s.ha
  · exact s.aodd
  · rw [hu]; exact s.uSmall
  · exact s.dyadic
  · rw [hu]; exact inputBinary55 s

theorem levelQ55 (s : Input55) (c : Case) (M n : Nat)
    (h : CaseAligned55 s c M) (hn : n∣M) :
    qAll c n (J55 s c M%n) (E55 s%n)=true := by
  have hu := alignedU55 s c M h
  have H := qAllFromEquations55 s.p s.q s.a s.b s.C s.d s.t n (J55 s c M) c
    s.hp s.hq (by have := s.pmin;omega) (by have := s.pmin;have := s.qbound;omega)
    (by rw [hu];exact s.tu) s.eqLeft (by rw [hu];exact s.eqRight)
    (alignedAS55 s c M h) s.detPos s.detDiv (congrReduce55 hn (alignedRel55 s c M h)) ?_
  · simpa only [hu] using H
  · simpa only [Nat.mod_add_mod] using detRepCong55 c.A c.S s.a s.C M n (alignedM55 s c M h) hn

/-- A witness using the actual residues at the current stage n. -/
def levelWitness55 (s : Input55) (c : Case) (M n l : Nat)
    [Fact l.Prime] (h : CaseAligned55 s c M) (hn : n∣M)
    (hl : 3<l) (hlp : l<s.p) (hL : l-1∣n) :
    LocalWitness55 l c (J55 s c M%n) (E55 s%n) := by
  have hu := alignedU55 s c M h
  let W := localWitnessFromEquations55 s.p s.q s.a s.b s.C s.d s.t c n (J55 s c M%n) l
    s.hp s.hq hl hlp (hlp.trans s.qbound) (by rw [hu];exact s.tu) s.eqLeft (by rw [hu];exact s.eqRight)
    hL (congrReduce55 hn (alignedRel55 s c M h)) (detRepCong55 c.A c.S s.a s.C M n (alignedM55 s c M h) hn)
  have h2 : (2:ZMod l)≠0 := natUnit55 (x:=2) (by decide) (by omega)
  have h3 : (3:ZMod l)≠0 := natUnit55 (x:=3) (by decide) hl
  refine ⟨W.x,W.y,W.hx,W.hx1,W.hy,W.hy1,?_,?_⟩
  · have he : E55 s%n%(l-1)=(s.t-c.u)%(l-1) := by
      rw [Nat.mod_mod_of_dvd _ hL,E55,hu]
    exact W.link.trans (congrArg (fun z : ZMod l => z*(W.x+1)^c.u) ((congrArg (fun k : Nat => (3:ZMod l)^k) he.symm).trans (powPeriodZ55 _ h3 (E55 s%n))))
  · rw [←powPeriodZ55 _ h2 (J55 s c M%n)]
    exact W.slope

theorem levelSmall55 (s : Input55) (c : Case) (M n : Nat) (F : Field)
    [Fact F.l.Prime]
    (h : CaseAligned55 s c M) (hn : n∣M)
    (hl : 3<F.l) (hlp : F.l<s.p) (hL : F.l-1∣n)
    (hf : fieldOK F=true) (hg : (F.root:ZMod F.l)≠0)
    (ho : orderOf (F.root:ZMod F.l)=F.l-1) :
    localOK (item c F) c.u (J55 s c M%n) (E55 s%n)=true :=
  smallFromLocal55 F c _ _ hl hf hg ho h.1 (levelWitness55 s c M n F.l h hn hl hlp hL)

theorem levelDirect55 (s : Input55) (c : Case) (M n l root : Nat)
    [Fact l.Prime]
    (h : CaseAligned55 s c M) (hn : n∣M)
    (hl : 3<l) (hlp : l<s.p) (hL : l-1∣n)
    (hg : (root:ZMod l)≠0) (ho : orderOf (root:ZMod l)=l-1) :
    directOK c (makeDirect c l root) (J55 s c M%n) (E55 s%n)=true := by
  have hp : (s.p:ZMod l)≠0 := fun h =>
    hlp.ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) s.hp).mp ((ZMod.natCast_eq_zero_iff s.p l).mp h))
  have hGb := Nat.dvd_trans (Nat.gcd_dvd_left c.A (l-1)) (alignedAb55 s c M h)
  let G := Nat.gcd c.A (l-1)
  have hGA : G∣c.A := Nat.gcd_dvd_left _ _
  have hGn : G∣n := (Nat.gcd_dvd_right _ _).trans hL
  have H := congrReduce55 hGn (detRepCong55 c.A c.S s.a s.C M n (alignedM55 s c M h) hn)
  have hJ : (c.S*s.a+J55 s c M%n)%G=0 := by
    change (J55 s c M%n+c.S*s.a)%G=(c.A*s.C)%G at H
    rw [Nat.mod_eq_zero_of_dvd (hGA.trans (Nat.dvd_mul_right _ _)),Nat.add_comm] at H
    exact H
  exact directFromLocal55 l root s.a s.b s.p (J55 s c M%n) (E55 s%n) c hl hg ho h.1 hp hGb hJ
    (levelWitness55 s c M n l h hn hl hlp hL) rfl

end Stage55
#print axioms Stage55.alignedRel55
#print axioms Stage55.inputReqDiv55
#print axioms Stage55.levelGood55
#print axioms Stage55.levelQ55
#print axioms Stage55.levelWitness55
#print axioms Stage55.levelSmall55
#print axioms Stage55.levelDirect55
