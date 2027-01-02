import MixLock117
import MainLock117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def baseLock117 (S a b k : ℕ) :=
  0<a ∧ a ≡ b [MOD modulusFamily117^2] ∧ a^k ≡ 1 [MOD S] ∧ fullMix114 (a^2208) S

theorem projectLock117 {u v S p C D R : ℕ}
    (hu : u ≡ 16777217 [MOD modulusFamily117]) (hv : v ≡ 1 [MOD modulusFamily117])
    (hs : 0<S) (hsu : S∣u) (hsv : v ≡ 1 [MOD S])
    (hp : p=47 ∨ p=139) (hc : (97*p).Coprime S)
    (hd : ∀ t : ℕ, t∣v → t ≡ 1 [MOD 97*p*S])
    (hC : baseLock117 S C 279896574222 3)
    (hD : baseLock117 S D 16777216 2)
    (hR : baseLock117 S R 110881854592 3) :
    ∃ a : ℕ, ∀ z : ℕ, z ≡ a [MOD 97*p] → ∀ n B : ℕ, ∃ i j k : ℕ, B ≤ i ∧ B ≤ j ∧ B ≤ k ∧
      C^i ≡ target114 z u v 0 [MOD (97*p*S)^n] ∧
      D^j ≡ target114 z u v 1 [MOD (97*p*S)^n] ∧
      R^k ≡ target114 z u v 2 [MOD (97*p*S)^n] := by
  have hm : 97*p∣modulusFamily117 := by rcases hp with rfl|rfl <;> decide
  have hm0 : 0<97*p*S := Nat.mul_pos (by omega) hs
  have hw : ∃ a e f g : ℕ, 3∣e ∧ 2∣f ∧ 3∣g ∧
      279896574222^e ≡ poly112 a 16777217 1 0 [MOD 97*p] ∧
      16777216^f ≡ poly112 a 16777217 1 1 [MOD 97*p] ∧
      110881854592^g ≡ poly112 a 16777217 1 2 [MOD 97*p] := by
    rcases hp with rfl|rfl
    · exact ⟨0,288,92,2208,by decide,by decide,by decide,by decide,by decide,by decide⟩
    exact ⟨47,1248,4,1824,by decide,by decide,by decide,by decide,by decide,by decide⟩
  obtain ⟨a,e,f,g,he,hf,hg,h0,h1,h2⟩ := hw
  refine ⟨a,?_⟩
  intro z hz n B
  have lift (c b l r i : ℕ) (hb : b=279896574222 ∨ b=16777216 ∨ b=110881854592)
      (h : baseLock117 S c b l) (hr : l∣r)
      (ht : b^r ≡ poly112 a 16777217 1 i [MOD 97*p]) :
      ∃ j : ℕ, B ≤ j ∧ c^j ≡ target114 z u v i [MOD (97*p*S)^n] := by
    apply powerFamily117 (e:=r) hm0 (mixLock117 hp hb h.1 h.2.1 hc h.2.2.2) _ n B
    have H := (hd _ (Nat.gcd_dvd_right (poly112 z u v i) v)).mul_right (target114 z u v i)
    unfold target114 at H
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),one_mul] at H
    apply Nat.ModEq.trans _ H
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    constructor
    · have hi : poly112 z 16777217 1 i ≡ poly112 a 16777217 1 i [MOD 97*p] := by
        unfold poly112
        split_ifs
        · exact (((hz.add_right 1).mul (hz.add_right 2)).mul_left _).add_right _
        · exact ((hz.mul (hz.add_right 2)).mul_left _).add_right _
        exact ((hz.mul (hz.add_right 1)).mul_left _).add_right _
      exact ((h.2.1.of_dvd (hm.trans (dvd_pow_self _ (by decide : 2≠0)))).pow r).trans
        (ht.trans (hi.symm.trans ((polyFamily117 hu hv z i).of_dvd hm).symm))
    obtain ⟨t,rfl⟩ := hr
    rw [pow_mul]
    have H' (w : ℕ) : u*w+v ≡ 1 [MOD S] := by
      simpa only [zero_add] using (dvd_mul_of_dvd_left hsu w).modEq_zero_nat.add hsv
    apply (h.2.2.1.pow t).trans
    rw [one_pow]
    unfold poly112
    split_ifs <;> exact (H' _).symm
  obtain ⟨i,hi,ei⟩ := lift _ _ _ _ _ (Or.inl rfl) hC he h0
  obtain ⟨j,hj,ej⟩ := lift _ _ _ _ _ (Or.inr (Or.inl rfl)) hD hf h1
  obtain ⟨k,hk,ek⟩ := lift _ _ _ _ _ (Or.inr (Or.inr rfl)) hR hg h2
  exact ⟨i,j,k,hi,hj,hk,ei,ej,ek⟩

end Stage117
