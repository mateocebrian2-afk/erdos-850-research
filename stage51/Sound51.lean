import Sieve51
namespace Stage51

theorem anyBelowWitness (f : Nat → Bool) (k i : Nat)
    (hi : i<k) (hf : f i=true) : anyBelow f k=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : i=k
    · subst i
      simp [anyBelow,hf]
    · have hlt : i<k := by omega
      simp [anyBelow,ih hlt]

theorem seekWitness (T : Item) (u w v i n t : Nat)
    (ht : t<n) (hh : hit T u w v (i+t*T.G)=true) :
    seek T u w v i n=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : t=n
    · subst t
      simp [seek,hh]
    · have hlt : t<n := by omega
      simp [seek,ih hlt]

/-- Every residue modulo m*k lies in exactly one of the k digits above its
    residue modulo m.  This is the completeness step of the search tree. -/
theorem digitComplete (m k J : Nat) (hm : 0<m) (hk : 0<k) :
    ∃ i : Nat, i<k ∧ J%m+i*m=J%(m*k) := by
  let i := (J%(m*k))/m
  have hn : 0<m*k := Nat.mul_pos hm hk
  have hlt := Nat.mod_lt J hn
  have hlt' : J%(m*k)<k*m := by rw [Nat.mul_comm k m]; exact hlt
  have hi : i<k := (Nat.div_lt_iff_lt_mul hm).mpr hlt'
  have he := Nat.mod_add_div (J%(m*k)) m
  rw [Nat.mod_mod_of_dvd J (Nat.dvd_mul_right m k),Nat.mul_comm m] at he
  exact ⟨i,hi,he⟩

/-- All arithmetic compatibility conditions are explicit.  A true global
    solution must satisfy these at every period; no assumed empty leaf is
    built into the predicate. -/
def Compatible (c : Case) (Ereq : Nat) : Prepared → Nat → Nat → Nat → Prop
  | [],_,_,_ => True
  | (k,ts)::rest,m,J,E =>
    0<k ∧
    good c (m*k) (J%(m*k)) (E%(m*k)) Ereq=true ∧
    qAll c (m*k) (J%(m*k)) (E%(m*k))=true ∧
    ts.all (fun t => localOK t c.u (J%(m*k)) (E%(m*k)))=true ∧
    Compatible c Ereq rest (m*k) J E

theorem walkComplete (c : Case) (Ereq : Nat) (ps : Prepared)
    (m J E : Nat) (hm : 0<m)
    (hc : Compatible c Ereq ps m J E) :
    walk c Ereq ps m (J%m) (E%m)=true := by
  induction ps generalizing m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k,ts⟩
    rcases hc with ⟨hk,hg,hq,hl,hr⟩
    obtain ⟨i,hi,hJ⟩ := digitComplete m k J hm hk
    obtain ⟨z,hz,hE⟩ := digitComplete m k E hm hk
    have hgood := hg
    unfold good at hgood
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at hgood
    have hA := hgood.1.1.1.1
    have hS := hgood.1.1.1.2
    have hrec := ih (m*k) (Nat.mul_pos hm hk) hr
    unfold walk
    apply anyBelowWitness _ k i hi
    rw [hJ]
    simp [hA,hS]
    apply anyBelowWitness _ k z hz
    rw [hE,hg,hq,hl,hrec]
    rfl

/-- A checked false tree refutes every compatible exponent pair. -/
theorem exclusionSound (fs : Fields) (Ereq : Nat) (c : Case)
    (hex : excluded fs Ereq c=true) (J E : Nat) :
    ¬Compatible c Ereq (prepare c fs) 1 J E := by
  intro hc
  have h := walkComplete c Ereq (prepare c fs) 1 J E (by decide) hc
  simp only [Nat.mod_one] at h
  unfold excluded at hex
  simp [h] at hex

end Stage51
#print axioms Stage51.anyBelowWitness
#print axioms Stage51.seekWitness
#print axioms Stage51.digitComplete
#print axioms Stage51.walkComplete
#print axioms Stage51.exclusionSound
