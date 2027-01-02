import Raise116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def outside116 (W p : ℕ) := W / p^(W.factorization p)

def threshold116 (u v W p : ℕ) :=
  capLift116 u v (pool114 u v * outside116 W p) p

def packet116 (u v W : ℕ) :=
  ∏ p ∈ W.primeFactors, p^(threshold116 u v W p)

theorem packetSpec116 {W : ℕ} (u v : ℕ) (hw : 0<W) :
    supported114 W (packet116 u v W) ∧
    ∀ p : ℕ, p.Prime → p∣W → p^(threshold116 u v W p)∣packet116 u v W := by
  unfold packet116
  have hh (p : ℕ) (h : p∈W.primeFactors) := Nat.mem_primeFactors.mp h
  refine ⟨⟨Finset.prod_pos (fun p h => pow_pos (hh p h).1.pos _),?_⟩,?_⟩
  · intro l hl h
    obtain ⟨p,hp,hd⟩ := hl.prime.exists_mem_finset_dvd h
    have e := (Nat.prime_dvd_prime_iff_eq hl (hh p hp).1).mp (hl.dvd_of_dvd_pow hd)
    exact e.symm ▸ (hh p hp).2.1
  intro p hp hd
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hw.ne'⟩)

theorem outsideSpec116 {P W L p h : ℕ} (hP : 0<P) (hW : 0<W)
    (hc : P.Coprime W) (hs : supported114 W L) (hp : p.Prime) (hd : p∣W) :
    let A := P * outside116 W p
    let M := P^h * outside116 L p
    0<A ∧ (¬p∣A) ∧ 0<M ∧ M∣A^M ∧ M*p^(L.factorization p)=P^h*L := by
  intro A M
  have ha : 0<A := Nat.mul_pos hP (Nat.ordCompl_pos p hW.ne')
  have hm : 0<M := Nat.mul_pos (pow_pos hP _) (Nat.ordCompl_pos p hs.1.ne')
  have hpa : ¬p∣A := by
    intro he
    have hx := (hp.dvd_mul.mp he).resolve_right (Nat.not_dvd_ordCompl hp hW.ne')
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hx hd)
  refine ⟨ha,hpa,hm,cap113 hm ha (Nat.lt_two_pow_self (n:=M)) ?_,?_⟩
  · intro q hq hqM
    rcases hq.dvd_mul.mp hqM with h|h
    · exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h) _
    have hqW := hs.2 q hq (h.trans (Nat.ordCompl_dvd L p))
    have hq' : ¬p∣q := fun hd' => Nat.not_dvd_ordCompl hp hs.1.ne' (hd'.trans h)
    exact dvd_mul_of_dvd_right (Nat.dvd_ordCompl_of_dvd_not_dvd hqW hq') _
  unfold M outside116
  rw [mul_assoc,Nat.div_mul_cancel (Nat.ordProj_dvd L p)]

end Stage116
