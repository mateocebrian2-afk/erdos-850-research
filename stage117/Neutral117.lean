import Depth117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem supportedOff117 {A L p : ℕ} (hA : 0<A) (hL : supported114 A L)
    (hpL : ¬p∣L) : L ∣ (outside116 A p)^L := by
  apply cap113 hL.1 (Nat.ordCompl_pos p hA.ne') (Nat.lt_two_pow_self (n:=L))
  intro q hq h
  exact Nat.dvd_ordCompl_of_dvd_not_dvd (hL.2 q hq h) (fun hd => hpL (hd.trans h))

theorem neutral117 {A L p q n : ℕ} (hA : 0<A) (hL : supported114 A L)
    (hpL : ¬p∣L) (hq : q.Prime)
    (hf : ∀ a : ℕ, q^a∣L → q^a∣n) (j : ℕ) :
    n*(q^(stride117 A p))^((outside116 A p)^L*j) ≡ n [MOD L] := by
  let c := outside116 L q
  let W := outside116 A p
  have hw : 0<W := Nat.ordCompl_pos p hA.ne'
  have hc : c∣W^L := (Nat.ordCompl_dvd L q).trans (supportedOff117 hA hL hpL)
  have ht : c.totient∣W.totient*W^L :=
    (Nat.totient_dvd_of_dvd hc).trans (totientBoundLift116 hw L)
  have he : c.totient∣stride117 A p*(W^L*j) := by
    refine ht.trans ⟨2*(p-1)*j,?_⟩
    unfold stride117 W
    ring
  have hu : (q^(stride117 A p))^(W^L*j) ≡ 1 [MOD c] := by
    rw [←pow_mul]
    obtain ⟨k,hk⟩ := he
    rw [hk,pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient (Nat.coprime_ordCompl hq hL.1.ne')).pow k
  have hh := hu.mul_left' (q^(L.factorization q))
  unfold c outside116 at hh
  rw [Nat.mul_div_cancel' (Nat.ordProj_dvd L q),mul_one] at hh
  obtain ⟨r,hr⟩ := hf _ (Nat.ordProj_dvd L q)
  rw [hr,mul_comm _ r,mul_assoc]
  exact hh.mul_left r

theorem extend117 {B n q : ℕ} (hs : supported114 B n) (hqp : 0<q) (hq : q∣B) (j : ℕ) :
    supported114 B (n*q^j) := by
  exact ⟨Nat.mul_pos hs.1 (pow_pos hqp _),fun l hl h =>
    (hl.dvd_mul.mp h).elim (hs.2 l hl) (fun hh => (hl.dvd_of_dvd_pow hh).trans hq)⟩

end Stage117
