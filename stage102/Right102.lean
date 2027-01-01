import Spread102

/-! No parity cost when both entries are congruent to 1. -/
namespace Stage102
open Stage95 Stage96 Stage97 Stage98 Stage99
set_option maxHeartbeats 1500000

theorem unitBox102 {A B W L : ℕ} (hL : 0<L) (h1 : L≤A) (h2 : L≤B)
    (hw : 0<W)
    (h3 : ∀ r s e : ℕ, 0<r → r*B≤s*A+e → s*A≤r*B+e → A*L≤r*W+e*A) :
    L^2≤2*W := by
  by_contra! h
  have ha : 0<A := by omega
  have hx : 4*(2*W)<(2*L)^2 := by rw [mul_pow]; omega
  obtain ⟨r,s,hn,hp,hh⟩ := box102 (B:=2*B+A) ha (by omega : 0<2*W) hx
  refine not_lt_of_ge (boxNat102 ha (by omega : 2*L≤2*A)
    (by omega : 2*L≤2*(2*B+A)) ?_ r s hn hp) hh
  intro i j e hi hij hb hc
  rw [mul_add,mul_left_comm i] at hb hc
  rw [mul_left_comm i,mul_left_comm A]
  rcases le_total i j with hu|hu
  · have hj : j=i+2*((j-i)/2) := by omega
    rw [hj,add_mul,mul_assoc] at hb hc
    have hh := h3 i ((j-i)/2) (e/2) hi (by omega) (by omega)
    have he := Nat.mul_le_mul_right A (show 2*(e/2)≤e by omega)
    rw [mul_assoc] at he
    omega
  have ht := Nat.mul_le_mul_right A hu
  have hv := Nat.le_mul_of_pos_left B hi
  have := Nat.mul_le_mul_right A (show 2*L≤e by omega)
  rw [mul_comm (2*L),mul_left_comm A] at this
  omega


theorem spreadTwo102 {M X Y k : ℕ} (hm : 0<M) (hx : 1<X) (hy : 1<Y)
    (hi : ∀ s r : ℕ, 0<s → 0<r → X^s≠Y^r)
    (he : X ≡ 1 [MOD M]) (hf : Y ≡ 1 [MOD M])
    {S : Finset ℕ} (hs : X.primeFactors ⊆ S) (ht : Y.primeFactors ⊆ S)
    {w : ℕ → ℕ} (hk : 0<k) (hw : ∀ p∈S, p^k≤2^(w p)) :
    (bits99 M k)^2 ≤ 2*width99 S w X Y := by
  obtain ⟨_,_,h3,h4⟩ := equalMass102 hm hx hy hi (by simpa only [one_pow] using he.pow 2)
    (he.trans hf.symm) hs ht hk hw
  have hh {Z : ℕ} (hz : 1<Z) (h : Z ≡ 1 [MOD M]) : M<Z := by
    have := Nat.le_of_dvd (show 0<Z-1 by omega) ((Nat.modEq_iff_dvd' hz.le).mp h.symm)
    omega
  exact unitBox102 (Nat.succ_pos _)
    (floor102 hm hk (massUpper99 (by omega) hs hw) (hh hx he))
    (floor102 hm hk (massUpper99 (by omega) ht hw) (hh hy hf)) h3
    (fun r s e hr => h4 r s e hr (Or.inr he))

theorem rightBound102 {x y k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hk : 0<k) :
    (bits99 ((x+1).gcd (y+1)) k)^2 ≤ 2*rowWidth99 x y 2 k := by
  have h1 : x+2 ≡ 1 [MOD (x+1).gcd (y+1)] := by
    simpa only [zero_add] using (Nat.gcd_dvd_left (x+1) (y+1)).modEq_zero_nat.add_right 1
  have h2 : y+2 ≡ 1 [MOD (x+1).gcd (y+1)] := by
    simpa only [zero_add] using (Nat.gcd_dvd_right (x+1) (y+1)).modEq_zero_nat.add_right 1
  unfold rowWidth99
  apply spreadTwo102 (Nat.gcd_pos_of_pos_left _ (by omega)) (by omega) (by omega)
    (fun _ _ h h' => rankTwo98 hx hxy hs (by decide : 2≤2) h h')
    h1 h2 _ (Finset.Subset.refl _) hk
  · intro p _
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) (p^k)).le
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨h,(hs 2 (by decide) p h).mp (Nat.dvd_of_mem_primeFactors hp),by omega⟩

theorem rightEscape102 {x y m k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hk : 0<k)
    (h : 2*rowWidth99 x y 2 k < (bits99 ((x+1).gcd (y+1)) k)^2) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  by_contra hn
  have hd : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  exact (not_le_of_gt h) (rightBound102 hx hxy (matchOfNoEscape96 hxy hd hn) hk)

end Stage102
