import Sound51
namespace Stage51

/-- The selected cyclic class is exhaustive once the index residue is known. -/
theorem localIndexComplete (T : Item) (u j e i : Nat)
    (hG : 0<T.G) (hL : T.G*T.N=T.L) (hi : i<T.L)
    (hres : i%T.G=(T.G-((((j%T.L)*T.l2)%T.L)%T.G*T.inv)%T.G)%T.G)
    (hh : hit T u (((j%T.L)*T.l2)%T.L) (((e%T.L)*T.l3)%T.L) i=true) :
    localOK T u j e=true := by
  let t := i/T.G
  have ht : t<T.N := (Nat.div_lt_iff_lt_mul hG).mpr (by rw [Nat.mul_comm T.N T.G,hL]; exact hi)
  have he := Nat.mod_add_div i T.G
  rw [hres] at he
  rw [Nat.mul_comm T.G] at he
  unfold localOK
  apply seekWitness _ _ _ _ _ _ t ht
  -- he identifies the exact index checked by seek.
  rw [he]
  exact hh

/-- In a checked field, every nonzero residue has a recorded exponent
    whose table value is that residue. -/
theorem fieldInverse (F : Field) (h : fieldOK F=true) (x : Nat)
    (hx : 0<x) (hlt : x<F.l) :
    F.lg[x]?.getD F.l < F.l-1 ∧
    F.ex[F.lg[x]?.getD F.l]?.getD 0=x := by
  unfold fieldOK at h
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at h
  have hidx : x-1 ∈ List.range (F.l-1) := List.mem_range.mpr (by omega)
  have H := List.all_eq_true.mp h.2 (x-1) hidx
  rw [show x-1+1=x by omega] at H
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at H
  exact ⟨of_decide_eq_true H.1,H.2⟩

/-- Finite recurrence validation gives the exact generator power at every
    table index. No unproved assertion about a primitive root is used. -/
theorem fieldExPower (F : Field) (h : fieldOK F=true) (hl : 1<F.l)
    (i : Nat) (hi : i<F.l-1) :
    F.ex[i]?.getD 0=F.root^i%F.l := by
  unfold fieldOK at h
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at h
  induction i with
  | zero =>
    rw [h.1.1.1.2,Nat.pow_zero,Nat.mod_eq_of_lt hl]
  | succ i ih =>
    have hi0 : i<F.l-1 := by omega
    have H := List.all_eq_true.mp h.1.2 i (List.mem_range.mpr hi0)
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at H
    have hr := H.1.1.2
    rw [Nat.mod_eq_of_lt hi] at hr
    rw [hr,ih hi0,Nat.pow_succ,Nat.mod_mul_mod]

end Stage51
#print axioms Stage51.localIndexComplete
#print axioms Stage51.fieldInverse

#print axioms Stage51.fieldExPower
