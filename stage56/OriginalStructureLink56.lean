import Structural56
import OriginalStructureData56
namespace Stage56
open Stage55
set_option maxHeartbeats 0

/-- Exact conclusion of the archived Cubic850.Baja23.basic theorem. -/
def ArchivedBasic56 (p q a b c d t u : Nat) : Prop :=
    Odd d ∧ Odd t ∧ t.Coprime u ∧ 5≤a ∧ Odd a ∧ ¬3∣a ∧ p^b<q ∧
    p^d∣3^(t-u)-1 ∧ p^d<3^((t-u)/2) ∧ c.Coprime d ∧ ¬3∣d ∧
    a<c ∧ 2^(a-2)∣t-u ∧ u≤29 ∧ 2^(10*c)<q^313

/-- The old two structural results supply precisely the input for the
    independently verified descending closure. Checked with verbatim
    data declarations for Baja23 and Descenso23; no old theorem is
    simulated or assumed in the data-only module. -/
theorem sourceDescendingFacts56 {p q a b c d t u : Nat}
    (s : Cubic850.Baja23 p q a b c d t u)
    (hb : ArchivedBasic56 p q a b c d t u)
    (hd : Cubic850.Descenso23 p q a b c d t u)
    (hu : u=5 ∨ u=7) : DescendingFacts56 p q a b c d t u := by
  obtain ⟨hdo,hto,hco,ha5,hao,hn3,hpq,hpd,hpd2,hcd,h3,hac,hdya,hu29,hbound⟩ := hb
  exact {
    hp:=s.hp,hq:=s.hq,pmin:=hd.pmin,q11:=s.q11,pPowQ:=hpq,
    a5:=ha5,aodd:=Nat.odd_iff.mp hao,b6:=s.b6,bpos:=s.bpos,d5:=s.d5,
    db:=s.db,dodd:=hdo,d3:=h3,uSmall:=hu,tu:=s.tu,
    copCD:=hcd,copTU:=hco,dyadic:=hdya,detPos:=hd.detPos,detDiv:=hd.detDiv,
    eqLeft:=s.left,eqRight:=s.right,tmax:=hd.tmax,small:=hd.small }

theorem noBajaFromArchived56 {p q a b c d t u : Nat}
    (s : Cubic850.Baja23 p q a b c d t u)
    (hb : ArchivedBasic56 p q a b c d t u)
    (hd : Cubic850.Descenso23 p q a b c d t u)
    (hu : u=5 ∨ u=7) (hc : FiniteChecks56) (hm : WeightedMatveevThree56) : False :=
  descendingClosure56 (sourceDescendingFacts56 s hb hd hu) hc hm
end Stage56
#print axioms Stage56.sourceDescendingFacts56
#print axioms Stage56.noBajaFromArchived56
