import Transmit115

/-! A single outside prime rejects both examples at first precision. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem primeSign115 {p s t r : ℕ} (hp : p.Prime)
    (hs : ¬r ≡ 1 [MOD s]) (hr : r*r ≡ 1 [MOD s])
    (h : (p ≡ 1 [MOD 3] ∧ p^t ≡ 1 [MOD s]) ∨ (p ≡ 2 [MOD 3] ∧ p^t ≡ r [MOD s])) :
    transfer115 p s 3 := by
  apply sign115 (t:=t) hs hr
  intro l hl hd
  rwa [(Nat.prime_dvd_prime_iff_eq hl hp).mp hd]

theorem reject115 {u s p q M x : ℕ} (hs : s∣u) (h3 : ¬3∣2*u)
    (hpp : p.Prime) (hqq : q.Prime) (he : 2*u+1=p*q)
    (hp : transfer115 p s 3) (hq : transfer115 q s 3)
    (hD : transfer115 (u-1+(1-u)) s 3)
    (hM : 0<M) (hd : pool114 u 1∣M) (hm : 3∣M) :
    ¬layer114 u 1 M x := by
  intro hl
  apply h3
  apply transmit115 hM hd hs hm _ hp hq hD hl
  intro l h h'
  rw [he] at h'
  exact (h.dvd_mul.mp h').imp (Nat.prime_dvd_prime_iff_eq h hpp).mp
    (Nat.prime_dvd_prime_iff_eq h hqq).mp

theorem rejectModel115 {M x : ℕ} (hM : 0<M) (hd : pool114 16777217 1∣M) (hm : 3∣M) :
    ¬layer114 16777217 1 M x := by
  have hp : Nat.Prime 5 := by decide
  have hq : Nat.Prime 6710887 := by norm_num
  have h : ¬ 256 ≡ 1 [MOD 257] := by decide
  have hr : 256*256 ≡ 1 [MOD 257] := by decide
  apply reject115 (s:=257) (by decide) (by decide) hp hq (by decide)
    (primeSign115 (t:=128) hp h hr (by decide)) (primeSign115 (t:=0) hq h hr (by decide)) _ hM hd hm
  apply sign115 (t:=8) h hr
  intro l hl h'
  have he := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
    (hl.dvd_of_dvd_pow (show l∣2^24 from h'))
  rw [he]
  decide

theorem rejectWide115 {M x : ℕ} (hM : 0<M) (hd : pool114 34668545 1∣M) (hm : 3∣M) :
    ¬layer114 34668545 1 M x := by
  have hp : Nat.Prime 53 := by decide
  have hq : Nat.Prime 1308247 := by norm_num
  have h : ¬ 4 ≡ 1 [MOD 5] := by decide
  have hr : 4*4 ≡ 1 [MOD 5] := by decide
  apply reject115 (s:=5) (by decide) (by decide) hp hq (by decide)
    (primeSign115 (t:=2) hp h hr (by decide)) (primeSign115 (t:=0) hq h hr (by decide)) _ hM hd hm
  apply sign115 (t:=2) h hr
  intro l hl h'
  change l∣2^16*23^2 at h'
  rcases hl.dvd_mul.mp h' with ha|ha
  · rw [(Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow ha)]
    decide
  rw [(Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 23)).mp (hl.dvd_of_dvd_pow ha)]
  decide

end Stage115
