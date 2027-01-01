import One91
import Nine92

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 1500000

/-- Finite test on the two largest factors in either order. The pair 3, 2
    belongs to the separate case of total excess six. -/
def Reject92 : Prop :=
  ∀ {a b c z d : ℕ}, 0 < z → z+d ≤ 7573500^2 * (a*b*c)^6 →
  (2 ≤ a ∧ a ≤ 38565) → (2 ≤ b ∧ b < a) → (1 ≤ c ∧ c < b) →
  a.Coprime c → 4 ≤ a → a.Coprime b → (d=1 ∨ d=2) →
  ((a^21 ∣ z ∧ b^21 ∣ z+d) ∨ (a^21 ∣ z+d ∧ b^21 ∣ z)) → False

/-- At slope at most 21/4 the 21st power of every local excess divides
    the corresponding upper entry, including at the boundary. -/
theorem excessPow92 {x y : ℕ} (hx : 0 < x) (hxy : x<y)
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      4*(y+i).factorization p ≤ 21*(x+i).factorization p) :
    ∀ i : ℕ, i≤2 → (upperPart90 (x+i) (y+i))^21 ∣ y+i := by
  intro i hi
  have hy : 0<y+i := by omega
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 (x+i) (y+i)) hy
  apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
  unfold upperPart90
  rw [Nat.factorization_pow, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow]
  intro p
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · have h := H i hi p hp
    omega
  rw [Nat.factorization_eq_zero_of_not_prime (y+i) hp]
  simp

private theorem max92 {a b c : ℕ} (ha : 2 ≤ a) (hb : b ≤ a) (hc : c ≤ a)
    (hm : a^21 ≤ 7573500^2*(a*b*c)^6) : a ≤ 38565 := by
  have ha0 : 0 < a := by omega
  have hu : a^3 ≤ 7573500^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a^18 by positivity)
    calc
      a^3*a^18 = a^21 := by rw [←pow_add]
      _ ≤ _ := hm
      _ ≤ 7573500^2*(a*a*a)^6 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left a hb) hc) _)
      _ = _ := by ring
  by_contra! h
  exact (by decide : ¬ (38566:ℕ)^3 ≤ 7573500^2)
    ((Nat.pow_le_pow_left (show 38566 ≤ a by omega) 3).trans hu)

private theorem lone92 {a : ℕ} (ha : 0 < a) (hl : 2^54 < 7573500^2*a^6)
    (hm : a^21 ≤ 7573500^2*a^6) : 3 ≤ a ∧ a ≤ 8 := by
  constructor
  · by_contra! h
    have hu := Nat.mul_le_mul_left (7573500^2) (Nat.pow_le_pow_left (show a≤2 by omega) 6)
    exact (by decide : ¬ (2:ℕ)^54 < 7573500^2*2^6) (hl.trans_le hu)
  have hu : a^15 ≤ 7573500^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<a^6 by positivity)
    rw [←pow_add]
    exact hm
  by_contra! h
  exact (by decide : ¬ (9:ℕ)^15 ≤ 7573500^2)
    ((Nat.pow_le_pow_left (show 9 ≤ a by omega) 15).trans hu)

private theorem smaller {a b : ℕ} (h : a ≤ b) (hb : 2 ≤ b) (hc : a.Coprime b) :
    a < b := by
  rcases h.eq_or_lt with rfl|e
  · simp [Nat.Coprime] at hc
    omega
  exact e

private theorem big92 {a b c : ℕ} (h6 : a*b*c ≠ 6) (hba : b<a) (hcb : c<b) (hc : 1≤c) :
    4 ≤ a := by
  by_contra! h
  apply h6
  rw [show a=3 by omega,show b=2 by omega,show c=1 by omega]

private theorem twoTight (test : Reject92) {a b c z d : ℕ} (hz : 0 < z)
    (hm : z+d ≤ 7573500^2 * (a*b*c)^6) (h6 : a*b*c ≠ 6)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hd : d=1 ∨ d=2) (h0 : a^21 ∣ z) (h1 : b^21 ∣ z+d)
    (hca : c ≤ a) (hcb : c ≤ b) : a = 1 ∨ b = 1 := by
  by_contra! h
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  rcases le_total b a with hba|hab'
  · have hm' := (Nat.le_of_dvd hz h0).trans ((Nat.le_add_right z d).trans hm)
    have hba' := smaller hba ha2 hab.symm
    have hcb' := smaller hcb hb2 hbc.symm
    exact test hz hm ⟨ha2,max92 ha2 hba hca hm'⟩ ⟨hb2,hba'⟩
      ⟨hc,hcb'⟩ hac (big92 h6 hba' hcb' hc) hab hd (Or.inl ⟨h0,h1⟩)
  · rw [mul_comm a b] at hm h6
    have hm' := (Nat.le_of_dvd (by omega) h1).trans hm
    have hab'' := smaller hab' hb2 hab
    have hca' := smaller hca ha2 hac.symm
    exact test hz hm ⟨hb2,max92 hb2 hab' hcb hm'⟩ ⟨ha2,hab''⟩
      ⟨hc,hca'⟩ hbc (big92 h6 hab'' hca' hc) hab.symm hd (Or.inr ⟨h1,h0⟩)

private theorem twoOnes (test : Reject92) {y u v w : ℕ} (hy : 0 < y)
    (hm : y+1 < 7573500^2 * (u*v*w)^6) (h6 : u*v*w ≠ 6)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (huv : u.Coprime v) (huw : u.Coprime w) (hvw : v.Coprime w)
    (h0 : u^21 ∣ y) (h1 : v^21 ∣ y+1) (h2 : w^21 ∣ y+2) :
    (u=1 ∧ v=1) ∨ (u=1 ∧ w=1) ∨ (v=1 ∧ w=1) := by
  have hUV := twoTight test (a:=u) (b:=v) (c:=w) (d:=1)
    hy hm.le h6 hu hv hw huv huw hvw (Or.inl rfl) h0 h1
  have hUW := twoTight test (a:=u) (b:=w) (c:=v) (d:=2) hy
    (by rw [mul_right_comm u w v]; omega) (by rwa [mul_right_comm u w v])
    hu hw hv huw huv hvw.symm (Or.inr rfl) h0 h2
  have hVW := twoTight test (a:=v) (b:=w) (c:=u) (d:=1) (Nat.succ_pos y)
    (by rw [show v*w*u = u*v*w by ring]; omega) (by rwa [show v*w*u = u*v*w by ring])
    hv hw hu hvw huv.symm huw.symm (Or.inl rfl) h1 h2
  omega

/-- A finite two-factor rejection and a separate exclusion of total
    excess six leave one position and a multiplier between four and eight. -/
theorem reduce92 (test : Reject92) {x y : ℕ} (hne : excess90 x y ≠ 6)
    (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      4*(y+i).factorization p ≤ 21*(x+i).factorization p) :
    ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i)=excess90 x y ∧
       (excess90 x y)^21 ∣ y+i ∧ 4≤excess90 x y ∧ excess90 x y≤8 := by
  have hx0 : 0<x := by omega
  have hy : 0<y := by omega
  have h2 : 2 ∣ y → 2 ∣ x := (hs 0 (by decide) 2 Nat.prime_two).mpr
  obtain ⟨he,hc⟩ := common91 (x:=x) hy
  have hm := upperSquare91 hx0 hxy hY h2
  have pos (i : ℕ) : 1 ≤ upperPart90 (x+i) (y+i) :=
    Nat.pos_of_dvd_of_pos (upperDvd91 _ _) (by omega)
  have D := excessPow92 hx0 hxy H
  have hp := excessProduct91 h2
  have hr := hm
  rw [hp] at hr hne
  have ht := twoOnes test hy hr hne (pos 0) (pos 1) (pos 2) (adjacent91 _ _)
    (endpoints91 h2) (adjacent91 (x+1) (y+1)) (D 0 (by decide)) (D 1 (by decide)) (D 2 (by decide))
  have hi : ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i)=excess90 x y := by
    rw [hp]
    rcases ht with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact ⟨2,by decide,by rw [a,b,one_mul,one_mul]⟩
    · exact ⟨1,by decide,by rw [a,b,one_mul,mul_one]⟩
    · exact ⟨0,by decide,by simp only [a,b,mul_one,add_zero]⟩
  obtain ⟨i,hi,hu⟩ := hi
  have d := D i hi
  rw [hu] at d
  have hl := (Nat.pow_le_pow_left hx 2).trans hY
  obtain ⟨hl',hu'⟩ := lone92 he (hl.trans_lt hm) ((Nat.le_of_dvd (by omega) d).trans (by omega))
  refine ⟨i,hi,hu,d,?_,hu'⟩
  by_contra! hn
  have h3 : excess90 x y = 3 := by omega
  rw [h3] at hc d
  exact nine92 hy hi (hc i hi) d (even91 hx hY rfl hc h2)

end Stage92
#print axioms Stage92.excessPow92
#print axioms Stage92.reduce92
