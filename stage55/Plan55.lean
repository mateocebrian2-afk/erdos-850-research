import Input55
import HybridSound52
namespace Stage55
open Stage51 Stage52 Stage54
set_option maxHeartbeats 0

def RootOK55 (l root n : Nat) : Prop :=
  l.Prime ∧ 3<l ∧ l<100000000 ∧ l-1∣n ∧
  (root:ZMod l)≠0 ∧ orderOf (root:ZMod l)=l-1

def FieldOK55 (F : Field) (n : Nat) : Prop :=
  RootOK55 F.l F.root n ∧ fieldOK F=true

def FieldPlanOK55 (fs : Fields) (m M : Nat) : Prop :=
  match fs with
  | [] => True
  | (k,ls)::rest => 0<k ∧ m*k∣M ∧
    (∀ F∈ls, FieldOK55 F (m*k)) ∧ FieldPlanOK55 rest (m*k) M

theorem compatibleFields55 (s : Input55) (c : Case) (M m req : Nat) (fs : Fields)
    (h : CaseAligned55 s c M) (hpart : M.gcd 4096∣64) (hreq : req∣E55 s)
    (hs : FieldPlanOK55 fs m M) :
    Stage51.Compatible c req (prepare c fs) m (J55 s c M) (E55 s) := by
  induction fs generalizing m with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨k,ls⟩
    rcases hs with ⟨hk,hn,hls,hr⟩
    change 0<k ∧ good c (m*k) _ _ req=true ∧ qAll c (m*k) _ _=true ∧
      (ls.map (item c)).all (fun t => localOK t c.u (J55 s c M%(m*k)) (E55 s%(m*k)))=true ∧ _
    refine ⟨hk,levelGood55 s c M (m*k) req h hn hpart hreq,levelQ55 s c M (m*k) h hn,?_,ih (m*k) hr⟩
    apply List.all_eq_true.mpr
    intro T hT
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hT
    obtain ⟨⟨hp,hl,hlim,hL,hg,ho⟩,hf⟩ := hls F hF
    letI : Fact F.l.Prime := ⟨hp⟩
    exact levelSmall55 s c M (m*k) F h hn hl (hlim.trans s.pmin) hL hf hg ho

theorem directPeriod55 (c : Case) (l g j e : Nat) :
    directOK c (makeDirect c l g) (j%(l-1)) (e%(l-1))=
      directOK c (makeDirect c l g) j e := by
  simp only [directOK,makeDirect,Nat.mod_mod,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right c.A (l-1))]

theorem smallPeriod55 (c : Case) (F : Field) (j e : Nat) :
    localOK (item c F) c.u (j%(F.l-1)) (e%(F.l-1))=localOK (item c F) c.u j e := by
  simp only [localOK,item,Nat.mod_mod]

def HybridEntryOK55 (c : Case) (ts : Array Test) (n : Nat) (pair : Nat×Nat) : Prop :=
  (∃ F : Field, ts[pair.1]?=some (.small (item c F)) ∧ pair.2=F.l-1 ∧ FieldOK55 F n) ∨
  (∃ l g : Nat, ts[pair.1]?=some (.large (makeDirect c l g)) ∧ pair.2=l-1 ∧ RootOK55 l g n)

def HybridPlanOK55 (c : Case) (ts : Array Test) (ps : Plan) (m M : Nat) : Prop :=
  match ps with
  | [] => True
  | (k,ids)::rest => 0<k ∧ m*k∣M ∧
    (∀ pair∈ids, HybridEntryOK55 c ts (m*k) pair) ∧ HybridPlanOK55 c ts rest (m*k) M

theorem hybridEntryTrue55 (s : Input55) (c : Case) (M n : Nat)
    (ts : Array Test) (pair : Nat×Nat) (h : CaseAligned55 s c M) (hn : n∣M)
    (hpair : HybridEntryOK55 c ts n pair) :
    evaluate c ts (pair.1,(J55 s c M%n)%pair.2,(E55 s%n)%pair.2)=true := by
  rcases hpair with ⟨F,hT,hL,⟨hp,hl,hlim,hd,hg,ho⟩,hf⟩|⟨l,g,hT,hL,hp,hl,hlim,hd,hg,ho⟩
  · letI : Fact F.l.Prime := ⟨hp⟩
    simp only [evaluate,hT,testOK,hL,smallPeriod55]
    exact levelSmall55 s c M n F h hn hl (hlim.trans s.pmin) hd hf hg ho
  · letI : Fact l.Prime := ⟨hp⟩
    simp only [evaluate,hT,testOK,hL,directPeriod55]
    exact levelDirect55 s c M n l g h hn hl (hlim.trans s.pmin) hd hg ho

theorem compatibleHybrid55 (s : Input55) (c : Case) (M m req : Nat) (ts : Array Test) (ps : Plan)
    (h : CaseAligned55 s c M) (hpart : M.gcd 4096∣64) (hreq : req∣E55 s)
    (hs : HybridPlanOK55 c ts ps m M) :
    Stage52.Compatible c req (evaluate c ts) ps m (J55 s c M) (E55 s) := by
  induction ps generalizing m with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨k,ids⟩
    rcases hs with ⟨hk,hn,hi,hr⟩
    refine ⟨hk,levelGood55 s c M (m*k) req h hn hpart hreq,levelQ55 s c M (m*k) h hn,?_,ih (m*k) hr⟩
    apply List.all_eq_true.mpr
    intro key hkey
    obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp hkey
    exact hybridEntryTrue55 s c M (m*k) ts pair h hn (hi pair hp)

theorem excludedFieldsArithmetic55 (s : Input55) (c : Case) (M req : Nat) (fs : Fields)
    (h : CaseAligned55 s c M) (hpart : M.gcd 4096∣64) (hreq : req∣E55 s)
    (hs : FieldPlanOK55 fs 1 M) (hex : excluded fs req c=true) : False :=
  exclusionSound fs req c hex _ _ (compatibleFields55 s c M 1 req fs h hpart hreq hs)

theorem excludedHybridArithmetic55 (s : Input55) (c : Case) (M req : Nat) (r : RawPlan)
    (h : CaseAligned55 s c M) (hpart : M.gcd 4096∣64) (hreq : req∣E55 s)
    (hs : HybridPlanOK55 c (prepareHybrid c r).1 (prepareHybrid c r).2 1 M)
    (hex : excludedMemo r req c=true) : False :=
  excludedMemoSound r req c hex _ _ (compatibleHybrid55 s c M 1 req _ _ h hpart hreq hs)

end Stage55
#print axioms Stage55.compatibleFields55
#print axioms Stage55.directPeriod55
#print axioms Stage55.hybridEntryTrue55
#print axioms Stage55.compatibleHybrid55
#print axioms Stage55.excludedFieldsArithmetic55
#print axioms Stage55.excludedHybridArithmetic55
