import Product91

namespace Stage91
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- For 2 ≤ a ≤ 62, exp26 a is the least multiple of φ(a) at least 26. The odd power lifts the idempotent
    to modulus a^26*b^26. The finite check verifies both residues directly. -/
private def exp26 (a : ℕ) :=
  ([0,0,26,26,26,28,26,30,28,30,28,30,28,36,30,
    32,32,32,30,36,32,36,30,44,32,40,36,36,36,28,
    32,30,32,40,32,48,36,36,36,48,32,40,36,42,40,
    48,44,46,32,42,40,32,48,52,36,40,48,36,28,58,
    32,60,30] : List ℕ).getD a 0

private def residue (a b d : ℕ) :=
  ((1+(b^(exp26 a)-1)^27)*d) % (a^26*b^26)

private def valid (a b d : ℕ) : Prop :=
  let r := residue a b d
  r % a^26 = d % a^26 ∧ r % b^26 = 0 ∧
  15147000^2 * (a*b*(min a b - 1))^6 < r

private instance decValid (a b d : ℕ) : Decidable (valid a b d) := by
  unfold valid
  infer_instance

private theorem certificate :
    ∀ a b : Fin 63, 2 ≤ a.val → 2 ≤ b.val → a.val.Coprime b.val →
      valid a.val b.val 1 ∧
       ((a.val=3 ∧ b.val=2) ∨ valid a.val b.val 2) := by decide +kernel

/-- For the two largest nontrivial factors, the CRT representative exceeds
    the upper bound unless (a,b,d)=(3,2,2). That case forces c=1. -/
private theorem twoLarge {a b c z d : ℕ}
    (hm : z+d ≤ 15147000^2 * (a*b*c)^6)
    (ha : 1 ≤ a ∧ a ≤ 62) (hb : 1 ≤ b ∧ b ≤ 62)
    (hab : a.Coprime b) (hcpos : 1 ≤ c) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hd : d=1 ∨ d=2)
    (h0 : a^26 ∣ z) (h1 : b^26 ∣ z+d) (hca : c ≤ a) (hcb : c ≤ b) :
    a = 1 ∨ b = 1 ∨ a*b*c = 6 := by
  by_contra! h
  have hc := certificate ⟨a,by omega⟩ ⟨b,by omega⟩
    (show 2 ≤ a by omega) (show 2 ≤ b by omega) hab
  have hca' : c < a := by
    rcases hca.eq_or_lt with rfl|e
    · simp [Nat.Coprime] at hac
      omega
    exact e
  have hcb' : c < b := by
    rcases hcb.eq_or_lt with rfl|e
    · simp [Nat.Coprime] at hbc
      omega
    exact e
  have ht : c ≤ min a b - 1 := by omega
  obtain ⟨hr0,hr1,hr2⟩ : valid a b d := by
    rcases hd with rfl|rfl
    · exact hc.1
    · rcases hc.2 with he|hv
      · have ha' : a = 3 := he.1
        have hb' : b = 2 := he.2
        have hc' : c = 1 := by omega
        exact False.elim (h.2.2 (by rw [ha',hb',hc']))
      exact hv
  have hz0 : z+d ≡ d [MOD a^26] := by
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr h0).add_right d
  have hz1 := Nat.modEq_zero_iff_dvd.mpr h1
  have hs : z+d ≡ residue a b d [MOD a^26*b^26] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (hab.pow 26 26)).mp
      ⟨hz0.trans (show residue a b d ≡ d [MOD a^26] from hr0).symm,
       hz1.trans (show residue a b d ≡ 0 [MOD b^26] from hr1).symm⟩
  have hr : residue a b d < a^26*b^26 := by
    have hpa : 0 < a := ha.1
    have hpb : 0 < b := hb.1
    exact Nat.mod_lt _ (by positivity)
  have he : residue a b d ≤ z+d := by
    unfold Nat.ModEq at hs
    rw [Nat.mod_eq_of_lt hr] at hs
    exact hs ▸ Nat.mod_le _ _
  have hm' := hm.trans (Nat.mul_le_mul_left (15147000^2)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left (a*b) ht) 6))
  exact hr2.not_ge (he.trans hm')

private theorem single {y e : ℕ} (h : 2^54 ≤ y+1)
    (hm : y+1 < 15147000^2 * e^6) (he : e^26 ≤ y+2) :
    e = 3 ∨ e = 4 ∨ e = 5 := by
  have hl : 3 ≤ e := by
    by_contra! hle
    have hm' := hm.trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show e ≤ 2 by omega) 6))
    exact (by decide : ¬ (2:ℕ)^54 < 15147000^2 * 2^6) (h.trans_lt hm')
  by_contra! hne
  have h6 : 6 ≤ e := by omega
  have hp : 15147000^2 < e^20 :=
    (by decide : (15147000:ℕ)^2 < 6^20).trans_le (Nat.pow_le_pow_left h6 20)
  have hf := Nat.mul_lt_mul_of_pos_right hp (by positivity : 0 < e^6)
  rw [←pow_add] at hf
  exact hf.not_ge (he.trans (by omega))

/-- At exponent 26 only the four total factors from 3 to 6 survive. -/
theorem wide91 {y u v w : ℕ} (h : 2^54 ≤ y+1)
    (hm : y+1 < 15147000^2 * (u*v*w)^6)
    (hu : 1 ≤ u ∧ u ≤ 62) (hv : 1 ≤ v ∧ v ≤ 62) (hw : 1 ≤ w ∧ w ≤ 62)
    (huv : u.Coprime v) (huw : u.Coprime w) (hvw : v.Coprime w)
    (h0 : u^26 ∣ y) (h1 : v^26 ∣ y+1) (h2 : w^26 ∣ y+2) :
    u*v*w = 3 ∨ u*v*w = 4 ∨ u*v*w = 5 ∨ u*v*w = 6 := by
  by_cases h6 : u*v*w = 6
  · exact Or.inr (Or.inr (Or.inr h6))
  have hUV := twoLarge (a:=u) (b:=v) (c:=w) (d:=1) hm.le hu hv huv hw.1 huw hvw (Or.inl rfl) h0 h1
  have hUW := twoLarge (a:=u) (b:=w) (c:=v) (d:=2) (z:=y)
    (by rw [mul_right_comm u w v]; omega) hu hw huw hv.1 huv hvw.symm (Or.inr rfl) h0 h2
  have hVW := twoLarge (a:=v) (b:=w) (c:=u) (d:=1) (z:=y+1)
    (by rw [show v*w*u = u*v*w by ring]; omega) hv hw hvw hu.1 huv.symm huw.symm (Or.inl rfl) h1 h2
  rw [mul_right_comm u w v] at hUW
  rw [show v*w*u = u*v*w by ring] at hVW
  have ht : (u=1 ∧ v=1) ∨ (u=1 ∧ w=1) ∨ (v=1 ∧ w=1) := by omega
  suffices hh : u*v*w=3 ∨ u*v*w=4 ∨ u*v*w=5 by omega
  apply single h hm
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [one_mul] using Nat.le_of_dvd (by omega : 0<y+2) h2
  · simpa only [one_mul,mul_one] using (Nat.le_of_dvd (Nat.succ_pos y) h1).trans
      (Nat.le_succ (y+1))
  · simpa only [mul_one] using (Nat.le_of_dvd (by omega : 0<y) h0).trans
      (show y ≤ y+2 by omega)

end Stage91
#print axioms Stage91.wide91
