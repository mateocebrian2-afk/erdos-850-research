import ScopeData55
namespace Stage55
open Stage51 Stage52 Stage54
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem registryRoot55 (l g n : Nat)
    (hm : (l,g)∈primeRegistry54.map (fun d => (d.l,d.g)))
    (hlo : 3<l) (hhi : l<100000000) (hL : l-1∣n) : RootOK55 l g n := by
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
  have hl := congrArg Prod.fst he
  have hg := congrArg Prod.snd he
  rcases primeOrder55 d (List.all_eq_true.mp allRegistryChecked54 d hd) with ⟨hp,hg0,hgl,ho⟩
  change d.l=l at hl
  change d.g=g at hg
  subst l
  subst g
  letI : Fact d.l.Prime := ⟨hp⟩
  exact ⟨hp,hlo,hhi,hL,natUnit55 hg0 hgl,ho⟩

theorem scopeRoot55 (l g n : Nat) (hm : (l,g)∈scopePairs55) (hL : l-1∣n) : RootOK55 l g n := by
  have H := List.all_eq_true.mp scopeRegistry55 (l,g) hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at H
  exact registryRoot55 l g n (List.contains_iff_mem.mp H.1.1) H.1.2 H.2 hL

theorem rawScope55 (l g n : Nat) (hm : (l,g)∈scopePairs55) (hL : l-1∣n) :
    rawOK55 (makeRaw (l,g)) n := by
  unfold makeRaw
  split
  · rename_i hsmall
    have H := makeFieldHeader55 l g
    change FieldOK55 (makeField l g) n
    refine ⟨?_,?_⟩
    · simpa only [H.1,H.2] using scopeRoot55 l g n hm hL
    · exact List.all_eq_true.mp scopeFields55 (l,g) (List.mem_filter.mpr ⟨hm,by simpa using hsmall⟩)
  · exact scopeRoot55 l g n hm hL

def scopeAudit55 (rs : Specs) (m M : Nat) : Bool :=
  match rs with
  | [] => true
  | (k,ls)::rest => (k>0) && M%(m*k)==0 &&
    ls.all (fun p => scopePairs55.contains p && (m*k)%(p.1-1)==0) &&
    scopeAudit55 rest (m*k) M

theorem scopeAuditSound55 (rs : Specs) (m M : Nat) (h : scopeAudit55 rs m M=true) :
    rawPlanOK55 (buildRaw rs) m M := by
  induction rs generalizing m with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨k,ls⟩
    simp only [scopeAudit55,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hk,hn⟩,hl⟩,hr⟩ := h
    refine ⟨hk,Nat.dvd_of_mod_eq_zero hn,?_,ih (m*k) hr⟩
    intro raw hm
    obtain ⟨⟨l,g⟩,hmem,rfl⟩ := List.mem_map.mp hm
    have H := List.all_eq_true.mp hl (l,g) hmem
    simp only [Bool.and_eq_true,beq_iff_eq] at H
    exact rawScope55 l g (m*k) (List.contains_iff_mem.mp H.1) (Nat.dvd_of_mod_eq_zero H.2)

theorem scopeAuditAll55 : scopeSpecs55.length=20 ∧
    scopeSpecs55.all (fun (M,rs) => 64%(M.gcd 4096)==0 && scopeAudit55 rs 1 M)=true := by native_decide

theorem scopeCompatible55 (s : Input55) (c : Case) (M : Nat) (rs : Specs)
    (hm : (M,rs)∈scopeSpecs55) (h : CaseAligned55 s c M)
    (h35 : 35∣c.A) :
    ∃ J E, let prep := prepareHybrid c (buildRaw rs)
      Stage52.Compatible c 64 (evaluate c prep.1) prep.2 1 J E := by
  have hreq := inputReqDiv55 s c M h
  have h5 : c.A%5=0 := Nat.mod_eq_zero_of_dvd ((by decide : 5∣35).trans h35)
  have h7 : c.A%7=0 := Nat.mod_eq_zero_of_dvd ((by decide : 7∣35).trans h35)
  simp only [req54,h5,h7,if_pos rfl] at hreq
  have H := List.all_eq_true.mp scopeAuditAll55.2 (M,rs) hm
  simp only [Bool.and_eq_true,beq_iff_eq] at H
  exact ⟨J55 s c M,E55 s,compatibleHybrid55 s c M 1 64 _ _ h (Nat.dvd_of_mod_eq_zero H.1) hreq
    (preparedValid55 c (buildRaw rs) 1 M (scopeAuditSound55 rs 1 M H.2))⟩

end Stage55
#print axioms Stage55.registryRoot55
#print axioms Stage55.scopeAuditSound55
#print axioms Stage55.scopeCompatible55
