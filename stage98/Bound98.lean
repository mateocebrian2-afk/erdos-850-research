import Count98

/-! Uniform bounds for all three lists. -/
namespace Stage98
open Stage97
set_option maxHeartbeats 1500000

theorem fibreCount98 {b F r U : ℕ} (hb : 0<b) (hf : 0<F) (hr : 0<r) (hu : b≤U^r) :
    (fibre98 F b).card ≤ U*r^b.primeFactors.card := by
  let f := fun u => top97 F b-step97 F b*u
  have hl : 0<step97 F b := Nat.div_pos (Nat.le_of_dvd hf (Nat.gcd_dvd_left F b))
    (Nat.gcd_pos_of_pos_left b hf)
  have he (u) (h : u∈fibre98 F b) : supported98 b (f u) ∧ f u+step97 F b*u=top97 F b ∧ 0<u := by
    obtain ⟨hp,A,ha,hA⟩ := (memFibre98 hb hf).mp h
    rw [show f u=A by unfold f; omega]
    exact ⟨ha,hA,hp⟩
  have hi : Set.InjOn f (↑(fibre98 F b) : Set ℕ) := by
    intro u hu v hv huv
    have := (he u hu).2.1
    have := (he v hv).2.1
    exact Nat.eq_of_mul_eq_mul_left hl (by omega)
  rw [←Finset.card_image_iff.mpr hi]
  apply supportedCount98 hb hr
  intro A h
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hs,heq,hp⟩ := he u hu
  have := Nat.mul_pos hl hp
  have : top97 F b ≤ b := Nat.div_le_self _ _
  exact ⟨hs,by omega⟩

theorem primeWeight98 {b : ℕ} (hb : 0<b) (w : ℕ) :
    w^b.primeFactors.card ≤ w^w*b := by
  have hl : (∏ _p ∈ b.primeFactors, w) ≤
      ∏ p ∈ b.primeFactors, (if p<w then w else 1)*p := by
    apply Finset.prod_le_prod (by intros; omega)
    intro p hp
    split
    · exact Nat.le_mul_of_pos_right _ (Nat.prime_of_mem_primeFactors hp).pos
    · rw [one_mul]; omega
  rw [Finset.prod_const, Finset.prod_mul_distrib,
    ←Finset.prod_filter (fun p => p<w) (fun _ => w),Finset.prod_const] at hl
  have hc : (b.primeFactors.filter (·<w)).card≤w := by
    rw [←Finset.card_range w]
    apply Finset.card_le_card
    exact fun p hp => Finset.mem_range.mpr (by simpa using (Finset.mem_filter.mp hp).2)
  refine hl.trans (Nat.mul_le_mul ?_ (Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b)))
  by_cases hw : 0<w
  · exact Nat.pow_le_pow_right hw hc
  rw [show w=0 by omega,show (b.primeFactors.filter (·<0)).card=0 by simp]

noncomputable def all98 (y F : ℕ) :=
  fibre98 F y ∪ fibre98 F (y+1) ∪ fibre98 F (y+2)

theorem allBound98 {y F r U : ℕ} (hy : 0<y) (hf : 0<F) (hr : 0<r) (hu : y+2≤U^r) :
    (all98 y F).card ≤ 3*r^(r^r)*U^2 := by
  have hl {b : ℕ} (hb : 0<b) (hle : b≤y+2) :
      (fibre98 F b).card ≤ r^(r^r)*U^2 := by
    have h := (primeWeight98 hb (r^r)).trans (Nat.mul_le_mul_left _ (hle.trans hu))
    have hh : r^b.primeFactors.card ≤ r^(r^r)*U := by
      apply (Nat.pow_le_pow_iff_left hr.ne').mp
      rw [mul_pow,←pow_mul,←pow_mul, mul_comm b.primeFactors.card, mul_comm (r^r) r]
      simpa only [←pow_mul] using h
    apply (fibreCount98 hb hf hr (hle.trans hu)).trans
    exact (Nat.mul_le_mul_left U hh).trans (by ring_nf; exact le_rfl)
  unfold all98
  apply (Finset.card_union_le _ _).trans
  have := Finset.card_union_le (fibre98 F y) (fibre98 F (y+1))
  have := hl hy (by omega)
  have := hl (b:=y+1) (by omega) (by omega)
  have := hl (b:=y+2) (by omega) le_rfl
  rw [mul_assoc 3]
  omega

end Stage98
