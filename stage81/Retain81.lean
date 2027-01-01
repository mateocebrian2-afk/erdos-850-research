import Translate81
import Coeff79

namespace Stage81
open Finset Stage79
set_option maxHeartbeats 1500000

private theorem left81 (k : ℕ) :
    (∏ j ∈ range k, ((k:ℚ)-j)) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ',Nat.factorial_succ]
    simp only [Nat.cast_succ, Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub,
      Nat.cast_mul, ih, mul_comm]

private theorem full81 (K k : ℕ) (hk : k≤K) :
    (∏ j ∈ (range (K+1)).erase k, ((k:ℚ)-j)) =
      (-1:ℚ)^(K-k)*k.factorial*(K-k).factorial := by
  induction K, hk using Nat.le_induction with
  | base =>
    rw [range_add_one,erase_insert (notMem_range_self),left81]
    simp
  | succ K hK ih =>
    rw [range_add_one,erase_insert_of_ne (by omega : K+1≠k),
      prod_insert (by simp),ih,show K+1-k=K-k+1 by omega,Nat.factorial_succ,pow_succ]
    rw [Nat.cast_mul,Nat.cast_succ,Nat.cast_add,Nat.cast_one,Nat.cast_sub hK]
    ring

/-- The integer coefficient at each retained node is K! times the
    corresponding rational Lagrange weight. -/
theorem weight81 (K k : ℕ) (T : Finset ℕ) (ht : T ⊆ range (K+1)) (hk : k ∈ T) :
    (coeff79 K (range (K+1) \ T) k : ℚ) *
      (∏ j ∈ T.erase k, ((k:ℚ)-j)) = K.factorial := by
  have hk' : k≤K := Nat.le_of_lt_succ (mem_range.mp (ht hk))
  have hs : range (K+1) \ T = (range (K+1)).erase k \ T.erase k := by
    ext j
    simp only [mem_sdiff,mem_erase]
    by_cases hj : j=k
    · simp [hj,hk]
    · simp [hj]
  unfold coeff79
  push_cast
  rw [mul_assoc,hs,prod_sdiff (erase_subset_erase k ht),full81 K k hk']
  have hf : (K.choose k:ℚ) * k.factorial * (K-k).factorial = K.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  calc
    _ = ((-1:ℚ)^(K-k))^2 * ((K.choose k:ℚ) * k.factorial * (K-k).factorial) := by ring
    _ = _ := by rw [←pow_mul,Nat.mul_comm (K-k) 2,pow_mul,hf]; norm_num

/-- A nonzero rational barycentric sum yields a nonzero integer sum. -/
private theorem nonzero81 (K : ℕ) (T : Finset ℕ) (f : ℕ → ℤ)
    (ht : T ⊆ range (K+1))
    (h : ∑ k ∈ T, (f k:ℚ) / (∏ j ∈ T.erase k, ((k:ℚ)-j)) ≠ 0) :
    ∑ k ∈ T, coeff79 K (range (K+1) \ T) k * f k ≠ 0 := by
  have he : ∑ k ∈ T, (coeff79 K (range (K+1) \ T) k:ℚ) * f k =
      (K.factorial:ℚ) * ∑ k ∈ T, (f k:ℚ) / (∏ j ∈ T.erase k, ((k:ℚ)-j)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hd : (∏ j ∈ T.erase k, ((k:ℚ)-j)) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hj).1.symm)
    rw [← mul_div_assoc,eq_div_iff hd,mul_right_comm,weight81 K k T ht hk]
  have hne := he.trans_ne (mul_ne_zero (show (K.factorial:ℚ) ≠ 0 by positivity) h)
  exact_mod_cast hne

/-- Select a size for which all subsets of the indicated size work.
    This permits a prescribed order of removal, independent of signs. -/
theorem size81 (K u : ℕ) (E S : Finset ℕ) (z : ℤ) (f : ℕ → ℤ)
    (hz : z ≠ 1) (hf : ∃ a ∈ E, f a ≠ 0)
    (hS : S ⊆ E) (hE : E ⊆ range (K+1))
    (h : ∀ a ∈ S, a+u ∈ E ∧ z * f (a+u) = f a) :
    ∃ n : ℕ, S.card < n ∧ n ≤ E.card ∧ ∀ T ⊆ E, T.card = n →
      ∑ k ∈ T, coeff79 K (range (K+1) \ T) k * f k ≠ 0 := by
  let v : ℕ → ℚ := fun a => a
  let g : ℚ → ℚ := fun a => f a.num.toNat
  have hv : Function.Injective v := Nat.cast_injective
  have hg (a : ℕ) : g (v a) = (f a:ℚ) := by simp [v,g]
  have hg0 : ∃ a ∈ E.image v, g a ≠ 0 := by
    obtain ⟨a,ha,ha'⟩ := hf
    exact ⟨v a, mem_image_of_mem v ha,by rw [hg]; exact_mod_cast ha'⟩
  have hstep : ∀ a ∈ S.image v, a+(u:ℚ) ∈ E.image v ∧ (z:ℚ) * g (a+u) = g a := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hbu,heq⟩ := h b hb
    rw [show v b+(u:ℚ) = v (b+u) by simp [v],hg,hg]
    exact ⟨mem_image_of_mem v hbu, by exact_mod_cast heq⟩
  obtain ⟨n,hs,hn,hne⟩ := retain81 (E.image v) (S.image v) u z g
    (by exact_mod_cast hz) hg0 (image_mono v hS) hstep
  rw [card_image_of_injective _ hv] at hs hn
  refine ⟨n,hs,hn,?_⟩
  intro T ht hc
  have H := hne (T.image v) (image_mono v ht) ((card_image_of_injective _ hv).trans hc)
  rw [sum_image hv.injOn] at H
  apply nonzero81 K T f (ht.trans hE)
  intro hzero
  apply H
  refine (sum_congr rfl ?_).trans hzero
  intro k _
  rw [hg,← image_erase hv,prod_image hv.injOn]

theorem subset81 (K u : ℕ) (E S : Finset ℕ) (z : ℤ) (f : ℕ → ℤ)
    (hz : z ≠ 1) (hf : ∃ a ∈ E, f a ≠ 0)
    (hS : S ⊆ E) (hE : E ⊆ range (K+1))
    (h : ∀ a ∈ S, a+u ∈ E ∧ z * f (a+u) = f a) :
    ∃ T : Finset ℕ, T ⊆ E ∧ S.card < T.card ∧
      ∑ k ∈ T, coeff79 K (range (K+1) \ T) k * f k ≠ 0 := by
  obtain ⟨n,hs,hn,hnz⟩ := size81 K u E S z f hz hf hS hE h
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hn
  exact ⟨T,ht,hc.symm ▸ hs,hnz T ht hc⟩

end Stage81

#print axioms Stage81.weight81
#print axioms Stage81.size81
#print axioms Stage81.subset81
