import Spec55
import ReducedCore54
import Round13Core54
namespace Stage56
open Stage51 Stage52 Stage54 Stage55
set_option maxHeartbeats 0

def reducedAudit56 (b : ReducedBundle54) : Bool :=
  specAudit55 b.spec 1 b.period && 64%(b.period.gcd 4096)==0 && b.cases.all validCase

theorem reducedCompatible56 (s : Input55) (b : ReducedBundle54) (c : Case)
    (hc : c∈b.cases) (ha : reducedAudit56 b=true)
    (h : Normalized54 s.B s.D s.u (reducedChart54 b c)) :
    ReducedCompatible54 b.spec c := by
  simp only [reducedAudit56,Bool.and_eq_true,beq_iff_eq] at ha
  exact specCompatible8AndReq55 s c b.period b.spec
    ⟨List.all_eq_true.mp ha.2 c hc,h⟩ (Nat.dvd_of_mod_eq_zero ha.1.2) ha.1.1

def direct13Audit56 (b : R13Bundle) : Bool :=
  specAudit55 b.spec 1 8648640 &&
  b.cases.all (fun c => validCase c && (b.req==8 || b.req==req54 c.A))

theorem direct13Compatible56 (s : Input55) (b : R13Bundle) (c : Case)
    (hc : c∈b.cases) (ha : direct13Audit56 b=true)
    (h : Normalized54 s.B s.D s.u (round13Chart c)) :
    R13Compatible b c := by
  simp only [direct13Audit56,Bool.and_eq_true] at ha
  have H := List.all_eq_true.mp ha.2 c hc
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at H
  have hc' : CaseAligned55 s c 8648640 := ⟨H.1,h⟩
  have req : b.req∣E55 s := by
    rcases H.2 with he|he
    · rw [he];exact inputReq8_55 s
    · rw [he];exact inputReqDiv55 s c 8648640 hc'
  exact ⟨J55 s c 8648640,E55 s,compatibleSpec55 s c 8648640 b.req b.spec hc' (by decide) req ha.1⟩

theorem validFromExcluded56 (fs : Fields) (req : Nat) (c : Case) (h : excluded fs req c=true) :
    validCase c=true := by
  exact (Bool.and_eq_true_iff.mp h).1

end Stage56
#print axioms Stage56.reducedCompatible56
#print axioms Stage56.direct13Compatible56
#print axioms Stage56.validFromExcluded56
