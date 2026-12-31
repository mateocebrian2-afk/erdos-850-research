import Dense53
import Plans51
import Compose50
import Dyadic54
namespace Stage54
open Stage51 Stage52
structure R13Bundle where
  spec : Specs
  req : Nat
  cases : List Case
def r13Checked (b : R13Bundle) : Bool := b.cases.all (excludedDense (buildRaw b.spec) b.req 128)
def round13Chart (c : Case) : Stage50.Chart := (c.u,8648640,c.A,c.S%(8648640/c.A))
def R13Compatible (b : R13Bundle) (c : Case) : Prop :=
  ∃ J E, let prep := prepareHybrid c (buildRaw b.spec)
    Stage52.Compatible c b.req (evaluate c prep.1) prep.2 1 J E
def planAudit13 (s : Specs) : Bool :=
  let (m,ok) := s.foldl (fun (n,b) (k,ls) =>
    (n*k,b && k>0 && ls.all (fun (l,g) => l>3 && l<100000000 && g>1 && g<l &&
      (n*k)%(l-1)==0 && n%(l-1)!=0))) (1,true)
  ok && m==8648640
end Stage54
