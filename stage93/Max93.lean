import Grid92
import Residues92
import One91

namespace Stage93
open Stage90 Stage91 Stage92
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

private def limit16 (a b : ℕ) :=
  7573500^2 * (a*b*(b-1))^6 / a^16

private def cell16 (a b : ℕ) : Bool :=
  a.gcd b != 1 || valid92 (a^16) (b^16)
    (longCandidate (a^16) (b^16)) (limit16 a b)

private def grid16 : Bool :=
  (List.range' 18 1007).all fun a => (List.range' 2 (a-2)).all (cell16 a)

private theorem checked16 : grid16 = true := by native_decide

private theorem local16 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (H : ∀ p : ℕ, p.Prime → 3*y.factorization p ≤ 16*x.factorization p) :
    (upperPart90 x y)^16 ∣ y := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
  unfold upperPart90
  rw [Nat.factorization_pow, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow]
  intro p
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · have h := H p hp
    omega
  rw [Nat.factorization_eq_zero_of_not_prime y hp]
  simp

private theorem smaller16 {a b : ℕ} (h : a ≤ b) (hb : 2 ≤ b) (hc : a.Coprime b) :
    a < b := by
  rcases h.eq_or_lt with rfl|e
  · simp [Nat.Coprime] at hc
    omega
  exact e

/-- Two nontrivial factors force the larger one to be at most 17. -/
private theorem reject16 {a b c U V d : ℕ} (ha : 18 ≤ a) (ht : a ≤ 1024)
    (hb : 2 ≤ b) (hba : b < a) (hcb : c < b) (hab : a.Coprime b)
    (hd : d=1 ∨ d=2) (hdiff : U+d=V ∨ V+d=U)
    (hU : U ≤ 7573500^2 * (a*b*c)^6) (hu : a^16 ∣ U) (hv : b^16 ∣ V) : False := by
  have hr := List.all_eq_true.mp checked16 a
    (List.mem_range'.mpr ⟨a-18,by omega,by omega⟩)
  have he := List.all_eq_true.mp hr b
    (List.mem_range'.mpr ⟨b-2,by omega,by omega⟩)
  have hg : a.gcd b = 1 := hab
  simp only [cell16,hg,bne_self_eq_false,Bool.false_or,valid92,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hi,h1⟩,h2⟩,h3⟩,h4⟩ := he
  obtain ⟨k,hk⟩ := hu
  have hh : k ≤ limit16 a b := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < a^16)).mpr
    rw [mul_comm,←hk]
    exact hU.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _))
  have hB : 2 ≤ b^16 := hb.trans (Nat.le_self_pow (by decide) _)
  apply avoid92 hB hh hd hi h1 h2 h3 h4
  rw [←hk]
  rcases hdiff with h|h
  · exact Or.inl (h.symm ▸ hv)
  right
  rw [←h]
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hv).add_right d

private theorem ordered16 {a b c U V d : ℕ}
    (hu : 0 < U) (ht : U ≤ 2^160) (hU : U ≤ 7573500^2*(a*b*c)^6)
    (hba : b ≤ a) (hcb : c ≤ b) (hc : 1 ≤ c) (hab : a.Coprime b) (hbc : b.Coprime c)
    (hd : d=1 ∨ d=2) (hdiff : U+d=V ∨ V+d=U)
    (h0 : a^16 ∣ U) (h1 : b^16 ∣ V) :
    a ≤ 23 ∧ a*b*c ≤ 4080 := by
  have hA := Nat.le_of_dvd hu h0
  have ht' : a ≤ 1024 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
    exact hA.trans (ht.trans (by decide))
  by_cases hb : 2 ≤ b
  · have hba' := smaller16 hba (by omega) hab.symm
    have hcb' := smaller16 hcb hb hbc.symm
    have hsmall : a < 18 := by
      by_contra! h
      exact reject16 h ht' hb hba' hcb' hab hd hdiff hU h0 h1
    exact ⟨by omega,Nat.mul_le_mul (Nat.mul_le_mul (by omega : a≤17)
      (by omega : b≤16)) (by omega : c≤15)⟩
  have hb' : b=1 := by omega
  have hc' : c=1 := by omega
  rw [hb',hc',mul_one,mul_one] at hU ⊢
  have h10 : a^10 ≤ 7573500^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a^6 from Nat.pow_pos (by omega))
    rw [←pow_add]
    exact hA.trans hU
  have h23 : a≤23 := by
    by_contra! h
    exact (by decide : ¬ (24:ℕ)^10 ≤ 7573500^2)
      ((Nat.pow_le_pow_left (by omega : 24≤a) 10).trans h10)
  omega

private theorem sorted16 {a b c z d : ℕ} (hz : 0 < z)
    (hm : z+d ≤ 7573500^2 * (a*b*c)^6) (ht : z+d ≤ 2^160)
    (hc : 1 ≤ c) (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hd : d=1 ∨ d=2) (h0 : a^16 ∣ z) (h1 : b^16 ∣ z+d)
    (hca : c ≤ a) (hcb : c ≤ b) :
    a ≤ 23 ∧ b ≤ 23 ∧ c ≤ 23 ∧ a*b*c ≤ 4080 := by
  rcases le_total b a with hba|hab'
  · obtain ⟨hs,hp⟩ := ordered16 hz (by omega) (by omega : z ≤ 7573500^2*(a*b*c)^6)
      hba hcb hc hab hbc hd (Or.inl rfl) h0 h1
    omega
  rw [mul_comm a b] at hm ⊢
  obtain ⟨hs,hp⟩ := ordered16 (by omega) ht hm hab' hca hc hab.symm hac hd (Or.inr rfl) h1 h0
  omega

private theorem all16 {y u v w : ℕ} (hy : 0 < y)
    (hm : y+1 < 7573500^2 * (u*v*w)^6) (ht : y+1 < 2^160)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (huv : u.Coprime v) (huw : u.Coprime w) (hvw : v.Coprime w)
    (h0 : u^16 ∣ y) (h1 : v^16 ∣ y+1) (h2 : w^16 ∣ y+2) :
    u ≤ 23 ∧ v ≤ 23 ∧ w ≤ 23 ∧ u*v*w ≤ 4080 := by
  have hUV := sorted16 (a:=u) (b:=v) (c:=w) (d:=1)
    hy hm.le ht.le hw huv huw hvw (Or.inl rfl) h0 h1
  have hUW := sorted16 (a:=u) (b:=w) (c:=v) (d:=2) hy
    (by rw [mul_right_comm u w v]; omega) (by omega)
    hv huw huv hvw.symm (Or.inr rfl) h0 h2
  have hVW := sorted16 (a:=v) (b:=w) (c:=u) (d:=1) (Nat.succ_pos y)
    (by rw [show v*w*u = u*v*w by ring]; omega) (by omega)
    hu hvw huv.symm huw.symm (Or.inl rfl) h1 h2
  rw [mul_right_comm u w v] at hUW
  rw [show v*w*u=u*v*w by ring] at hVW
  omega

/-- Under the non-strict 16/3 slope bound, the product of the excesses
    is at most 4080 and every individual excess is at most 23. -/
theorem maxProduct93 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hY : (x+1)^2 ≤ y+1)
    (ht : y+1 < 2^160) (h2 : 2∣y → 2∣x)
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      3*(y+i).factorization p ≤ 16*(x+i).factorization p) :
    excess90 x y ≤ 4080 ∧ ∀ i : ℕ, i≤2 → upperPart90 (x+i) (y+i) ≤ 23 := by
  have hy : 0<y := hx.trans hxy
  have hm := upperSquare91 hx hxy hY h2
  have pos (i : ℕ) : 1 ≤ upperPart90 (x+i) (y+i) :=
    Nat.pos_of_dvd_of_pos (upperDvd91 _ _) (by omega)
  have D (i : ℕ) (hi : i≤2) := local16 (by omega : 0<x+i) (by omega : 0<y+i) (H i hi)
  rw [excessProduct91 h2] at hm ⊢
  have hh := all16 hy hm ht (pos 0) (pos 1) (pos 2)
    (adjacent91 _ _) (endpoints91 h2) (adjacent91 (x+1) (y+1))
    (D 0 (by decide)) (D 1 (by decide)) (D 2 (by decide))
  refine ⟨hh.2.2.2,?_⟩
  intro i hi
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
  · exact hh.1
  · exact hh.2.1
  exact hh.2.2.1

theorem max93 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hY : (x+1)^2 ≤ y+1)
    (ht : y+1 < 2^160) (h2 : 2∣y → 2∣x)
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      3*(y+i).factorization p ≤ 16*(x+i).factorization p) :
    ∀ i : ℕ, i≤2 → upperPart90 (x+i) (y+i) ≤ 23 :=
  (maxProduct93 hx hxy hY ht h2 H).2

end Stage93
#print axioms Stage93.maxProduct93
#print axioms Stage93.max93
