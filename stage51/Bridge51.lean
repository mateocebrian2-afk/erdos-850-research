import DigitCert51
namespace Stage51

theorem samePairsContains (xs ys : List (Nat × Nat)) (p : Nat × Nat)
    (h : samePairs xs ys=true) (hp : p∈xs) : p∈ys := by
  unfold samePairs at h
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at h
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h.1.2 p hp)

/-- Explicit bridge from the exhaustive parent computation, verified parent
    list, transport, and digit refutation certificate to a contradiction. -/
theorem certifiedNoLift
    (fs : Fields) (large ls : List (Nat × Nat)) (parent : Case) (t : Lift)
    (text : String) (Jp Ep J E : Nat)
    (hcheck : samePairs (parentPairs fs large parent) t.pairs=true)
    (hM : (prepare parent fs).foldl (fun n (k,_) => n*k) 1=t.m)
    (hparent : Compatible parent 64 (prepare parent fs) 1 Jp Ep)
    (hbig : (large.map (fun (l,g) => makeDirect parent l g)).all
      (fun d => directOK parent d (Jp%t.m) (Ep%t.m))=true)
    (hcert : verifyDigitCert ls t text=true)
    (hm : 0<t.m) (hk : 0<t.k)
    (hJ : J%t.m=t.lam*(Jp%t.m)%t.m) (hE : E%t.m=Ep%t.m)
    (hg : good t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k)) 64=true)
    (hq : qAll t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k))=true)
    (hl : (ls.map (fun (l,g) => makeDirect t.child l g)).all
      (fun d => directOK t.child d (J%(t.m*t.k)) (E%(t.m*t.k)))=true) : False := by
  have hp := parentComplete fs large parent t.m Jp Ep hM hparent hbig
  have hp' := samePairsContains _ _ _ hcheck hp
  have hcan := candidateComplete t (Jp%t.m) (Ep%t.m) J E hm hk hp' hJ hE
  exact digitCertSound ls t text hcert _ hcan hg hq hl

end Stage51
#print axioms Stage51.samePairsContains
#print axioms Stage51.certifiedNoLift

