import Engine84
import FieldData88

namespace Stage88
open Stage83 Stage84

/-- The subgroup and index depend only on the auxiliary field.
    The two columns that depend on u and d are filled separately. -/
def tune88 (A d u : Nat) (E : Field84) : Field84 :=
  let F := E.F
  let X := Array.ofFn (fun j : Fin F.G.size =>
    powTab83 F.l 9 (1+2^A * at83 F.G j.val) u)
  let W := Array.ofFn (fun j : Fin F.G.size => at83 F.G ((d*j.val)%F.G.size))
  ⟨{F with X := X}, E.I, W⟩

def ready88 (l g : Nat) : Option Field84 :=
  let E := make84 1 1 l g
  if g%l != 0 && verified84 l E.F.G E.I then some E else none

/-- The field tables are shared by all exponent pairs. -/
def bank88 (N : Nat) : List Field84 :=
  (data88 N).filterMap fun z => ready88 z.1 z.2

end Stage88
