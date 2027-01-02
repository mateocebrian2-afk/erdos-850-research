import LiftFamily117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096


theorem projectedFamily117 {u v r p : ℕ}
    (hu : u ≡ 16777217 [MOD modulusFamily117]) (hv : v ≡ 1 [MOD modulusFamily117])
    (hv' : v.Prime) (hr : 0<r) (he : r ≡ 6710887 [MOD modulusFamily117^2])
    (hp : p=47 ∨ p=139) :
    ∃ a : ℕ, ∀ z : ℕ, z ≡ a [MOD 97*p] → ∀ n B : ℕ, ∃ i j k : ℕ, B ≤ i ∧ B ≤ j ∧ B ≤ k ∧
      5^i ≡ target114 z u v 0 [MOD (97*p)^n] ∧
      2^j ≡ target114 z u v 1 [MOD (97*p)^n] ∧
      r^k ≡ target114 z u v 2 [MOD (97*p)^n] := by
  have hm : 97*p∣modulusFamily117 := by rcases hp with rfl|rfl <;> decide
  have hm0 : 0<97*p := by omega
  have hw : ∃ a e f g : ℕ, 5^e ≡ poly112 a 16777217 1 0 [MOD 97*p] ∧
      2^f ≡ poly112 a 16777217 1 1 [MOD 97*p] ∧
      6710887^g ≡ poly112 a 16777217 1 2 [MOD 97*p] := by
    rcases hp with rfl|rfl
    · exact ⟨0,768,2208,2208,by decide,by decide,by decide⟩
    exact ⟨47,192,96,1440,by decide,by decide,by decide⟩
  obtain ⟨a,e,f,g,h0,h1,h2⟩ := hw
  refine ⟨a,?_⟩
  intro z hz n B
  have ht (i : ℕ) : poly112 a 16777217 1 i ≡ target114 z u v i [MOD 97*p] := by
    have hi : poly112 z 16777217 1 i ≡ poly112 a 16777217 1 i [MOD 97*p] := by
      unfold poly112
      split_ifs
      · exact (((hz.add_right 1).mul (hz.add_right 2)).mul_left _).add_right _
      · exact ((hz.mul (hz.add_right 2)).mul_left _).add_right _
      exact ((hz.mul (hz.add_right 1)).mul_left _).add_right _
    apply (hi.symm.trans ((polyFamily117 hu hv z i).of_dvd hm).symm).trans
    have hg : (poly112 z u v i).gcd v ≡ 1 [MOD 97*p] := by
      rcases (Nat.dvd_prime hv').mp (Nat.gcd_dvd_right (poly112 z u v i) v) with hh|hh
      · rw [hh]
      rw [hh];exact hv.of_dvd hm
    have H := hg.mul_right (target114 z u v i)
    unfold target114 at H
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),one_mul] at H
  have he' := (he.of_dvd (hm.trans (dvd_pow_self _ (by decide : 2≠0)))).pow g
  obtain ⟨i,hi,ei⟩ := powerFamily117 hm0 (baseFamily117 hp (by decide : 5=2 ∨ 5=5 ∨ 5=6710887))
    (h0.trans (ht 0)) n B
  obtain ⟨j,hj,ej⟩ := powerFamily117 hm0 (baseFamily117 hp (by decide : 2=2 ∨ 2=5 ∨ 2=6710887))
    (h1.trans (ht 1)) n B
  obtain ⟨k,hk,ek⟩ := powerFamily117 hm0 (actualFamily117 hp hr he)
    (he'.trans (h2.trans (ht 2))) n B
  exact ⟨i,j,k,hi,hj,hk,ei,ej,ek⟩

end Stage117
