import Rad91

namespace Stage91
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def limit (a b : ℕ) := 7573500^2 * (a*b*(b-1))^6

private def residue (u v d : ℕ) :=
  ((v : ℤ) * (v.gcdA u) * d % (u*v)).toNat

/-- Verify a candidate modulo u*v before using it as a lower bound. -/
private def valid (u v d M : ℕ) : Prop :=
  let r := residue u v d
  r % u = d % u ∧ r % v = 0 ∧ r < u*v ∧ M < r

private instance decValid (u v d M : ℕ) : Decidable (valid u v d M) := by
  unfold valid
  infer_instance

private def both (u v M : ℕ) : Prop :=
  u.Coprime v ∧ valid u v 1 M ∧ valid u v 2 M

private instance decBoth (u v M : ℕ) : Decidable (both u v M) := by
  unfold both
  infer_instance

private def checkPair (a b : ℕ) : Bool :=
  let M := limit a b
  let u := mod91 a
  let v := mod91 b
  decide (b<2) || decide (¬a.Coprime b) || decide (M<u) || decide (M<v) ||
    decide (both u v M ∧ both v u M)

private def checkRow (a : ℕ) : Bool :=
  decide (a<2) || decide (7573500^2*a^18 < mod91 a) ||
    (List.range a).all (checkPair a)

/-- Filtering by the two individual height bounds leaves 584 ordered
    pairs a>b. The check covers both orientations and both distances. -/
private theorem table : (List.range 12149).all checkRow = true := by native_decide

private theorem fromTable {a b : ℕ} (ha : 2 ≤ a ∧ a ≤ 12148) (hb : 2 ≤ b ∧ b < a)
    (hab : a.Coprime b) (hu : mod91 a ≤ limit a b) (hv : mod91 b ≤ limit a b) :
    both (mod91 a) (mod91 b) (limit a b) ∧ both (mod91 b) (mod91 a) (limit a b) := by
  have hh : mod91 a ≤ 7573500^2*a^18 := calc
    _ ≤ limit a b := hu
    _ ≤ 7573500^2*(a*a*a)^6 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left a hb.2.le) (by omega)) 6)
    _ = _ := by ring
  have hr := List.all_eq_true.mp table a (List.mem_range.mpr (by omega))
  simp only [checkRow, Bool.or_eq_true, decide_eq_true_eq] at hr
  have hc := hr.resolve_left (not_or.mpr ⟨not_lt.mpr ha.1,not_lt.mpr hh⟩)
  have hp := List.all_eq_true.mp hc b (List.mem_range.mpr hb.2)
  simp only [checkPair, Bool.or_eq_true, decide_eq_true_eq] at hp
  exact hp.resolve_left (not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨not_lt.mpr hb.1, not_not.mpr hab⟩, not_lt.mpr hu⟩, not_lt.mpr hv⟩)

private theorem exclude {z d u v M : ℕ} (hm : z+d ≤ M)
    (hd : d=1 ∨ d=2) (h0 : u ∣ z) (h1 : v ∣ z+d) (h : both u v M) : False := by
  obtain ⟨hu,hv,hr,hl⟩ : valid u v d M := by
    rcases hd with rfl|rfl
    · exact h.2.1
    · exact h.2.2
  have hz0 : z+d ≡ d [MOD u] := by
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr h0).add_right d
  have hs : z+d ≡ residue u v d [MOD u*v] :=
    (Nat.modEq_and_modEq_iff_modEq_mul h.1).mp
      ⟨hz0.trans (show residue u v d ≡ d [MOD u] from hu).symm,
       (Nat.modEq_zero_iff_dvd.mpr h1).trans
        (show residue u v d ≡ 0 [MOD v] from hv).symm⟩
  have hlt : z+d < residue u v d := hm.trans_lt hl
  exact hlt.ne (hs.eq_of_lt_of_lt (hlt.trans hr) hr)

private theorem limitBound {a b c z d : ℕ} (hm : z+d ≤ 7573500^2 * (a*b*c)^6)
    (hc : 1 ≤ c ∧ c < b) : z+d ≤ limit a b :=
  hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left (a*b) (by omega)) 6))

theorem tightCRT91 {a b c z d : ℕ} (hz : 0<z) (hm : z+d ≤ 7573500^2 * (a*b*c)^6)
    (ha : 2 ≤ a ∧ a ≤ 12148) (hb : 2 ≤ b ∧ b < a) (hc : 1 ≤ c ∧ c < b)
    (hab : a.Coprime b) (hd : d=1 ∨ d=2) (h0 : mod91 a ∣ z) (h1 : mod91 b ∣ z+d) : False := by
  have hu := limitBound hm hc
  have ht := fromTable ha hb hab ((Nat.le_of_dvd hz h0).trans (by omega))
    ((Nat.le_of_dvd (by omega) h1).trans hu)
  exact exclude hu hd h0 h1 ht.1

theorem tightRev91 {a b c z d : ℕ} (hz : 0<z) (hm : z+d ≤ 7573500^2 * (a*b*c)^6)
    (ha : 2 ≤ a ∧ a ≤ 12148) (hb : 2 ≤ b ∧ b < a) (hc : 1 ≤ c ∧ c < b)
    (hab : a.Coprime b) (hd : d=1 ∨ d=2) (h0 : mod91 a ∣ z+d) (h1 : mod91 b ∣ z) : False := by
  have hu := limitBound hm hc
  have ht := fromTable ha hb hab ((Nat.le_of_dvd (by omega) h0).trans hu)
    ((Nat.le_of_dvd hz h1).trans (by omega))
  exact exclude hu hd h1 h0 ht.2

end Stage91
#print axioms Stage91.tightCRT91
#print axioms Stage91.tightRev91
