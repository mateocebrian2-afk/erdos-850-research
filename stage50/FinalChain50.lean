import Compose50
namespace Stage50
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem part30 : w13.all (fun c => base17.contains c || extra.contains c)=true := by native_decide
theorem emptyExtra : active extras17 fextra=[] := by native_decide
theorem len0 : init.length=(bits f0).length := by native_decide
theorem len11 : r11.length=(bits f11).length := by native_decide
theorem len13 : r13.length=(bits f13).length := by native_decide
theorem lenExtra : extras17.length=(bits fextra).length := by native_decide
theorem len17 : (base17.flatMap (fun p => (children p 17).map (fun c => (p,c)))).length=(bits f17).length := by native_decide
theorem len19 : (roots12.flatMap (fun p => (children p 19).map (fun c => (p,c)))).length=(bits f19).length := by native_decide
theorem len23 : (roots12.flatMap (fun p => (children p 23).map (fun c => (p,c)))).length=(bits f23).length := by native_decide
theorem len29 : (roots12.flatMap (fun p => (children p 29).map (fun c => (p,c)))).length=(bits f29).length := by native_decide

/-- All branch-specific assumptions are explicit.  The eight Rejects premises
    are exactly the local modular exclusions still to certify individually.
    No old Stage45 frontier or fixed-a stage enters this theorem. -/
theorem conditionalClosure (good : Chart → Prop) (B : Nat)
    (hB : 0<B) (hcap : B<420000000000)
    (href : Refines good) (hdiv : ∀ c, good c → A c∣B)
    (hstart : ∃ c, c∈init ∧ good c)
    (h0 : Rejects good init f0)
    (h11 : Rejects good r11 f11)
    (h13 : Rejects good r13 f13)
    (hx : Rejects good extras17 fextra)
    (h17 : ProjRejects good base17 17 f17)
    (h19 : ProjRejects good roots12 19 f19)
    (h23 : ProjRejects good roots12 23 f23)
    (h29 : ProjRejects good roots12 29 f29) : False := by
  obtain ⟨p,hp,hgp⟩ := hstart
  have hp0 : p∈w0 := goodActive good init f0 len0 h0 p hp hgp
  obtain ⟨p11,hp11,hg11⟩ := stepGood good href w0 11 f11 len11 h11 p hp0 hgp
  obtain ⟨p13,hp13,hg13⟩ := stepGood good href w11 13 f13 len13 h13 p11 hp11 hg11
  have hp13' : p13∈w13 := hp13
  have H := List.all_eq_true.mp part30 p13 hp13'
  rcases Bool.or_eq_true_iff.mp H with H|H
  · have hb : p13∈base17 := List.contains_iff_mem.mp H
    obtain ⟨d17,hr12⟩ := forcePrime good B href hdiv base17 17 f17 len17 h17 grow17 p13 hb hg13
    obtain ⟨d19,_⟩ := forcePrime good B href hdiv roots12 19 f19 len19 h19 grow19 p13 hr12 hg13
    obtain ⟨d23,_⟩ := forcePrime good B href hdiv roots12 23 f23 len23 h23 grow23 p13 hr12 hg13
    obtain ⟨d29,_⟩ := forcePrime good B href hdiv roots12 29 f29 len29 h29 grow29 p13 hr12 hg13
    have ha := List.all_eq_true.mp rootValues p13 hr12
    have ha' : A p13=2162160 ∨ A p13=2882880 ∨ A p13=4324320 ∨ A p13=8648640 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at ha
      rcases ha with ((h|h)|h)|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have cop17 : (A p13).Coprime 17 := by
      rcases ha' with h|h|h|h <;> rw [h] <;> decide
    have cop19 : (A p13*17).Coprime 19 := by
      rcases ha' with h|h|h|h <;> rw [h] <;> decide
    have cop23 : (A p13*17*19).Coprime 23 := by
      rcases ha' with h|h|h|h <;> rw [h] <;> decide
    have cop29 : (A p13*17*19*23).Coprime 29 := by
      rcases ha' with h|h|h|h <;> rw [h] <;> decide
    have d1 := cop17.mul_dvd_of_dvd_of_dvd (hdiv p13 hg13) d17
    have d2 := cop19.mul_dvd_of_dvd_of_dvd d1 d19
    have d3 := cop23.mul_dvd_of_dvd_of_dvd d2 d23
    have d4 := cop29.mul_dvd_of_dvd_of_dvd d3 d29
    have lo := Nat.le_of_dvd hB d4
    have low : 465817912560≤A p13*17*19*23*29 := by
      rcases ha' with h|h|h|h <;> rw [h] <;> decide
    omega
  · have he : p13∈extra := List.contains_iff_mem.mp H
    obtain ⟨c,hc,_⟩ := stepGood good href extra 17 fextra lenExtra hx p13 he hg13
    rw [show extra.flatMap (fun p => children p 17)=extras17 from rfl,emptyExtra] at hc
    exact List.not_mem_nil hc

end Stage50
#print axioms Stage50.conditionalClosure

