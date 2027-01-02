import PowersProbe113

/-!
For any height bound and any finite level the central numerator can be an actual power of 2.
Both reverse tests then hold at once, with separate witnesses 11 and 19.
Even all three rows modulo (55*56*57)^L have representatives on the
correct prime supports. The outer rows themselves have no such guarantee.
-/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

def reverseProbe113 (u n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ 2*u+1 ∧ ¬p^2 ∣ 2*u+1 ∧
  n ≡ 1 [MOD u*p] ∧ ¬p^2 ∣ n-1 ∧ (2+u)*n+u ≡ 1 [MOD p^2]

private theorem revProbe113 {u n : ℕ} (h : u ≡ 39396 [MOD 11^2*19^2])
    (hn : n=3135*u+1) {p : ℕ} (hp : p=11 ∨ p=19) : reverseProbe113 u n p := by
  have H := h.of_dvd (show p^2∣11^2*19^2 by rcases hp with rfl|rfl <;> decide)
  have he := (H.mul_left 2).add_right 1
  subst n
  refine ⟨by rcases hp with rfl|rfl <;> decide,
    (he.dvd_iff (by exact dvd_pow_self p (by decide : 2≠0))).mpr ?_,
    fun h => ?_,?_,?_,?_⟩
  · rcases hp with rfl|rfl <;> decide
  · have := (he.dvd_iff (dvd_refl _)).mp h
    exact (show ¬p^2∣2*39396+1 by rcases hp with rfl|rfl <;> decide) this
  · apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel,mul_comm 3135]
    exact Nat.mul_dvd_mul_left u (by rcases hp with rfl|rfl <;> decide)
  · rw [Nat.add_sub_cancel]
    intro h
    have := ((H.mul_left 3135).dvd_iff (dvd_refl _)).mp h
    exact (show ¬p^2∣3135*39396 by rcases hp with rfl|rfl <;> decide) this
  · exact (((H.add_left 2).mul ((H.mul_left 3135).add_right 1)).add H).trans
      (by rcases hp with rfl|rfl <;> decide)

theorem allProbe113 (L B : ℕ) :
    ∃ k e f u : ℕ, B<k ∧ B<e ∧ B<f ∧ B<u ∧
      2^k = 3135*u+1 ∧
      (∀ p : ℕ, p.Prime → p∣2^k → p∣u-1) ∧
      (u-1).factorization 2 = 6 ∧ u*7^2 ≡ (u-1)/64 [MOD 8] ∧
      3192*u+1 ≡ 1+u*56 [MOD 64] ∧ 3080*u+1+u*56 ≡ 1 [MOD 64] ∧
      (∀ i : ℕ, i=0 ∨ i=2 → (poly112 55 u 1 i ≡ 1 [MOD 8]) ∧
        ¬poly112 55 u 1 i ≡ 1 [MOD 16]) ∧
      reverseProbe113 u (2^k) 11 ∧ reverseProbe113 u (2^k) 19 ∧
      11^L ∣ 3192*u+1 ∧ 19^L ∣ 3080*u+1 ∧
      11^e ≡ 3192*u+1 [MOD (55*56*57)^L] ∧
      19^f ≡ 3080*u+1 [MOD (55*56*57)^L] ∧
      47 ∣ 3192*u+1 ∧ ¬47 ∣ 55 := by
  let m := 3*L+10
  let R := m+3135*(B+1)
  obtain ⟨k,e,f,hk,hel,hfl,hA,hC,h47,h3135⟩ :=
    powersProbe113 m R (by unfold m;omega) (Nat.le_add_right _ _)
  have hk0 : 3135*(B+1)<2^k :=
    ((Nat.le_add_left _ _).trans hk).trans_lt Nat.lt_two_pow_self
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : 1≤2^k)).mp h3135.symm
  have he : 2^k=3135*u+1 := by omega
  have eA : 56*2^k=55*(3192*u+1)+1 := by rw [he]; ring
  have eC : 56*2^k+1=57*(3080*u+1) := by rw [he]; ring
  rw [eA] at hA h47
  rw [eC] at hC
  have divA : 55*(55*56*57)^L∣43890^m := by
    unfold m
    rw [add_comm,pow_add,pow_mul]
    exact Nat.mul_dvd_mul (by decide)
      (pow_dvd_pow_of_dvd (by decide : 55*56*57∣43890^3) L)
  have divC : 57*(55*56*57)^L∣43890^m := by
    unfold m
    rw [add_comm,pow_add,pow_mul]
    exact Nat.mul_dvd_mul (by decide)
      (pow_dvd_pow_of_dvd (by decide : 55*56*57∣43890^3) L)
  have hA' := Nat.ModEq.add_right_cancel' 1 hA
  have hrA := Nat.ModEq.mul_left_cancel' (by decide : 55≠0) (hA'.of_dvd divA)
  have hrC := Nat.ModEq.mul_left_cancel' (by decide : 57≠0) (hC.of_dvd divC)
  unfold R m at hk hel hfl
  have h11 : 3192*u+1 ≡ 0 [MOD 11^2] := by
    have H := Nat.ModEq.mul_left_cancel' (by decide : 55≠0)
      (hA'.of_dvd (show 55*11^2∣43890^m from
        dvd_trans (by decide : 55*11^2∣43890^3) (pow_dvd_pow _ (by unfold m;omega))))
    exact H.symm.trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega)))
  have h19 : 3080*u+1 ≡ 0 [MOD 19^2] := by
    have H := Nat.ModEq.mul_left_cancel' (by decide : 57≠0)
      (hC.of_dvd (show 57*19^2∣43890^m from
        dvd_trans (by decide : 57*19^2∣43890^3) (pow_dvd_pow _ (by unfold m;omega))))
    exact H.symm.trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega)))
  have hr : u ≡ 39396 [MOD 11^2*19^2] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp
    exact ⟨Nat.ModEq.cancel_left_of_coprime (c:=3192) (by decide)
      (Nat.ModEq.add_right_cancel' 1 (h11.trans (by decide))),
      Nat.ModEq.cancel_left_of_coprime (c:=3080) (by decide)
      (Nat.ModEq.add_right_cancel' 1 (h19.trans (by decide)))⟩
  have hs : u%512=65 := by
    have H := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : 9≤k))
    rw [he] at H
    exact Nat.ModEq.cancel_left_of_coprime (m:=512) (c:=3135) (b:=65) (by decide)
      (Nat.ModEq.add_right_cancel' 1 (H.trans (by decide)))
  have hd := digits112 (x:=55) (v:=1) (a:=3) (z:=7) (u:=u)
    Nat.prime_two (by decide) (by decide) (by decide) (by omega)
  refine ⟨k,e,f,u,by omega,by omega,by omega,by omega,he,?_,?_,?_,?_,?_,hd.2.2,
    revProbe113 hr he (Or.inl rfl),revProbe113 hr he (Or.inr rfl),?_,?_,
    hrA,hrC,?_,by decide⟩
  · intro p hp hp2
    exact (hp.dvd_of_dvd_pow hp2).trans (by omega : 2∣u-1)
  · have hfac := fun i : ℕ => Nat.prime_two.pow_dvd_iff_le_factorization
      (k:=i) (by omega : u-1≠0)
    have h6 := (hfac 6).mp (by norm_num;omega)
    have h7 := mt (hfac 7).mpr (by norm_num;omega)
    omega
  · unfold Nat.ModEq
    norm_num
    omega
  · simpa only [poly112,↓reduceIte,Nat.reduceAdd,Nat.reduceMul,mul_comm u 3192] using hd.1
  · simpa only [poly112,↓reduceIte,Nat.reduceAdd,Nat.reduceMul,mul_comm u 3080] using hd.2.1
  · exact (hrA.dvd_iff (pow_dvd_pow_of_dvd (by decide : 11∣55*56*57) L)).mp
      (pow_dvd_pow _ (by omega))
  · exact (hrC.dvd_iff (pow_dvd_pow_of_dvd (by decide : 19∣55*56*57) L)).mp
      (pow_dvd_pow _ (by omega))
  · have H : 55*(3192*u+1) ≡ 55*0 [MOD 47] :=
      Nat.ModEq.add_right_cancel' 1 h47
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime (by decide) H)
end Stage113
