import Height113

/-! Conditional only on the stated rational logarithmic estimate.
The divisors here are the actual multipliers. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

theorem cap113 {n D K : ℕ} (hn : 0<n) (hd : 0<D) (hk : n<2^K)
    (hs : ∀ p : ℕ, p.Prime → p∣n → p∣D) : n∣D^K := by
  apply (Nat.factorization_prime_le_iff_dvd hn.ne' (pow_pos hd K).ne').mp
  intro p hp
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : p∣n
  · have hh := hp.factorization_pos_of_dvd hd.ne' (hs p hp h)
    have h1 := Nat.pow_le_pow_left hp.two_le (n.factorization p)
    have h2 := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
    have h3 : n.factorization p<K := by
      by_contra! hle
      exact hk.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) hle).trans (h1.trans h2))
    exact h3.le.trans (Nat.le_mul_of_pos_right _ hh)
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  exact Nat.zero_le _

theorem finite113 (hlog : logInput113) {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) :
    let K := bits113 (2*u+v)
    match113 u v ↔ u≠v ∧ ∃ d L n Q H g : ℕ, Test113 u v d L n Q H (g^2) ∧
      n∣(u-v+(v-u))^K ∧ Q∣(2*u+v)^(2*K) ∧ n<2^K ∧ Q<2^(2*K) ∧
      lifts113 u d n Q (g^2) n Q := by
  intro K
  constructor
  · rintro ⟨x,y,hx,hxy,hs,he⟩
    have hne := (cube111 hx hxy hs hu hv he).1
    have hsz : y+2<2^K := height113 hlog hx hxy hs hu hv hc he
    obtain ⟨d,L,n,Q,H,g,t,_,ey,hn,hq,hl⟩ := data113 hx hxy hs hu hv hc he
    obtain ⟨_,e2⟩ := (exact113 hu t).mp hl
    rw [←mul_pow,←ey] at e2
    have nn := Nat.pos_of_mul_pos_right (show 0<n*g by omega)
    have ng := Nat.pos_of_mul_pos_left (show 0<n*g by omega)
    have nq : 0<Q := by rw [t.eq];have := t.hl;positivity
    have sn : n<2^K := (Nat.le_mul_of_pos_right n ng).trans_lt (by omega)
    have sq' : Q<2^(2*K) := by
      have hh := Nat.le_mul_of_pos_right Q t.hH
      have hh' := Nat.pow_lt_pow_left (show y+1<2^K by omega) (by decide : 2≠0)
      rw [mul_comm 2 K,pow_mul]
      omega
    exact ⟨hne,d,L,n,Q,H,g,t,cap113 nn (by omega) sn hn,cap113 nq (by omega) sq' hq,sn,sq',hl⟩
  rintro ⟨_,d,L,n,Q,H,g,t,_,_,_,_,hl⟩
  obtain ⟨x,y,hx,hxy,_,_,hs,he⟩ := recover113 hu t hl
  exact ⟨x,y,hx,hxy,hs,he⟩

end Stage113
