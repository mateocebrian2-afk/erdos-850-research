import One91
namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

/-- Finite test on the two largest excess factors, in either order. -/
def Reject91 : Prop :=
  ∀ {a b c z d : ℕ}, 0 < z → z+d ≤ 7573500^2 * (a*b*c)^6 →
  (2 ≤ a ∧ a ≤ 12148) → (2 ≤ b ∧ b < a) → (1 ≤ c ∧ c < b) →
  a.Coprime b → (d=1 ∨ d=2) →
  ((mod91 a ∣ z ∧ mod91 b ∣ z+d) ∨ (mod91 a ∣ z+d ∧ mod91 b ∣ z)) → False

private theorem smaller {a b : ℕ} (h : a ≤ b) (hb : 2 ≤ b) (hc : a.Coprime b) :
    a < b := by
  rcases h.eq_or_lt with rfl|e
  · simp [Nat.Coprime] at hc
    omega
  exact e

private theorem twoTight (test : Reject91) {a b c z d : ℕ} (hz : 0 < z)
    (hm : z+d ≤ 7573500^2 * (a*b*c)^6)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hd : d=1 ∨ d=2) (h0 : mod91 a ∣ z) (h1 : mod91 b ∣ z+d)
    (hca : c ≤ a) (hcb : c ≤ b) : a = 1 ∨ b = 1 := by
  by_contra! h
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  rcases le_total b a with hba|hab'
  · have hm' := (Nat.le_of_dvd hz h0).trans ((Nat.le_add_right z d).trans hm)
    exact test hz hm ⟨ha2,max91 ha2 hba hca hm'⟩ ⟨hb2,smaller hba ha2 hab.symm⟩
      ⟨hc,smaller hcb hb2 hbc.symm⟩ hab hd (Or.inl ⟨h0,h1⟩)
  · rw [mul_comm a b] at hm
    have hm' := (Nat.le_of_dvd (by omega) h1).trans hm
    exact test hz hm ⟨hb2,max91 hb2 hab' hcb hm'⟩ ⟨ha2,smaller hab' hb2 hab⟩
      ⟨hc,smaller hca ha2 hac.symm⟩ hab.symm hd (Or.inr ⟨h1,h0⟩)


private theorem twoOnes (test : Reject91) {y u v w : ℕ} (hy : 0 < y)
    (hm : y+1 < 7573500^2 * (u*v*w)^6)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (huv : u.Coprime v) (huw : u.Coprime w) (hvw : v.Coprime w)
    (h0 : mod91 u ∣ y) (h1 : mod91 v ∣ y+1) (h2 : mod91 w ∣ y+2) :
    (u=1 ∧ v=1) ∨ (u=1 ∧ w=1) ∨ (v=1 ∧ w=1) := by
  have hUV := twoTight test (a:=u) (b:=v) (c:=w) (d:=1)
    hy hm.le hu hv hw huv huw hvw (Or.inl rfl) h0 h1
  have hUW := twoTight test (a:=u) (b:=w) (c:=v) (d:=2) hy
    (by rw [mul_right_comm u w v]; omega) hu hw hv huw huv hvw.symm (Or.inr rfl) h0 h2
  have hVW := twoTight test (a:=v) (b:=w) (c:=u) (d:=1) (Nat.succ_pos y)
    (by rw [show v*w*u = u*v*w by ring]; omega) hv hw hu hvw huv.symm huw.symm (Or.inl rfl) h1 h2
  omega

theorem singleSpot91 (test : Reject91) {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y)
    (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i →
      4*(y+i).factorization p < 21*(x+i).factorization p) :
    ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i)=excess90 x y ∧
       mod91 (excess90 x y) ∣ y+i ∧ (excess90 x y=3 ∨ excess90 x y=4) := by
  have hx0 : 0<x := by omega
  have hy : 0<y := by omega
  have h2 : 2 ∣ y → 2 ∣ x := (hs 0 (by decide) 2 Nat.prime_two).mpr
  have he := (common91 (x:=x) hy).1
  have hm := upperSquare91 hx0 hxy hY h2
  have pos (i : ℕ) : 1 ≤ upperPart90 (x+i) (y+i) :=
    Nat.pos_of_dvd_of_pos (upperDvd91 _ _) (by omega)
  have D (i : ℕ) (hi : i≤2) := radDvd91 (by omega : 0<x+i)
    (by omega : 0<y+i) (hs i hi) (H i hi)
  have hp := excessProduct91 h2
  have hr := hm
  rw [hp] at hr
  have ht := twoOnes test hy hr (pos 0) (pos 1) (pos 2) (adjacent91 _ _)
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
  exact ⟨i,hi,hu,d,lone91 he (hl.trans_lt hm) ((Nat.le_of_dvd (by omega) d).trans (by omega))⟩

end Stage91
#print axioms Stage91.singleSpot91
