import CriticalLift116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem saturate116 {B n M t : ℕ} (hm : 0<M) (hn : supported114 B n)
    (ht : n ≡ t [MOD M]) (hd : ¬n∣M) :
    ∃ q : ℕ, saturatedLift116 B M t q := by
  let g := n.gcd M
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hm
  have hgn : g∣n := Nat.gcd_dvd_left _ _
  have h1 : n/g≠1 := by
    intro he
    have he' := Nat.mul_div_cancel' hgn
    rw [he,mul_one] at he'
    exact hd (he' ▸ (Nat.gcd_dvd_right n M : g∣M))
  obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd h1
  refine ⟨q,hq,hn.2 _ hq (hqn.trans (Nat.div_dvd_of_dvd hgn)),?_⟩
  rw [←ht.gcd_eq]
  exact (Nat.coprime_div_gcd_div_gcd hg).of_dvd_left hqn

theorem smallGcd116 {A k B n : ℕ} (ha : 0<A) (hb : B∣A)
    (hn : supported114 B n) (hl : n.gcd (A^k)<2^k) : n∣A^k := by
  by_contra hd
  obtain ⟨q,hq,hqb,hc⟩ := saturate116 (pow_pos ha k) hn Nat.ModEq.rfl hd
  have hd' : q^k∣n.gcd (A^k) := by
    apply (hc.pow_left k).dvd_of_dvd_mul_left
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    exact pow_dvd_pow_of_dvd (hqb.trans hb) k
  exact hl.not_ge ((Nat.pow_le_pow_left hq.two_le k).trans
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (pow_pos ha _)) hd'))

end Stage116
