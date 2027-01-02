import Main115

/-! Transporting layers. Once the screens are certified, each remaining
condition only needs one digit per prime above the denominator. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2400000

theorem changeLayer116 {u v M N K z w : ℕ} (hN : 0<N)
    (hd : pool114 u v∣N) (hv : 0<v)
    (hm : ∀ q : ℕ, q.Prime → q∣N → q∣M)
    (hk : ∀ q : ℕ, q.Prime → q∣N → q∣K)
    (hz : z ≡ w [MOD v*K]) (hl : layer114 u v M z)
    (hs : ∀ i : ℕ, i≤2 → screen114 (base114 u v i) N (target114 w u v i)) :
    layer114 u v N w := by
  have hP : block95 z ≡ block95 w [MOD v*K] :=
    (hz.mul (hz.add_right 1)).mul (hz.add_right 2)
  have hw := (hP.dvd_iff (dvd_mul_right _ _)).mp hl.1
  have he : u*block95 z/v ≡ u*block95 w/v [MOD K] := by
    apply Nat.ModEq.mul_left_cancel' hv.ne'
    rw [Nat.mul_div_cancel' (dvd_mul_of_dvd_right hl.1 _),
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right hw _)]
    exact hP.mul_left _
  have hx := hz.of_dvd (dvd_mul_left K v)
  have ht (i : ℕ) (q : ℕ) (hq : q.Prime) (hqN : q∣N) :
      q∣target114 z u v i ↔ q∣target114 w u v i :=
    (project114 hv hz).2.dvd_iff (hk q hq hqN)
  refine ⟨hw,?_,?_⟩
  · intro i hi
    obtain ⟨hc,hg,hb⟩ := hl.2.1 i hi
    refine ⟨hs i hi,?_,?_⟩
    · obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd hg.ne'
      have hqN := (hc.1.2 q hq hqg).trans ((baseDvd114 u v i).trans hd)
      have hqt := (ht i q hq hqN).mp (hqg.trans (Nat.gcd_dvd_left _ _))
      exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hN)
        (Nat.dvd_gcd hqt hqN))
    intro q hq hqN
    have hqK := hk q hq hqN
    exact ((hx.add_right i).dvd_iff hqK).symm.trans
      ((hb q hq (hm q hq hqN)).trans (((hx.add he).add_right i).dvd_iff hqK))
  intro i j hi hj hij
  apply Nat.coprime_of_dvd
  intro q hq hqi hqj
  have hqN := hqi.trans (Nat.gcd_dvd_right _ _)
  have hqM := hm q hq hqN
  have h1 := (ht i q hq hqN).mpr (hqi.trans (Nat.gcd_dvd_left _ _))
  have h2 := (ht j q hq hqN).mpr (hqj.trans (Nat.gcd_dvd_left _ _))
  have hg := Nat.dvd_gcd (Nat.dvd_gcd h1 hqM) (Nat.dvd_gcd h2 hqM)
  rw [(hl.2.2 i j hi hj hij).gcd_eq_one] at hg
  exact hq.not_dvd_one hg

theorem rebuild116 {u v A p b d z w : ℕ} (hA : 0<A) (hd : pool114 u v∣A)
    (hp : p.Prime) (_hpA : ¬p∣A) (hv : 0<v) (hb : 0<b) (_hk : 0<d)
    (hz : z ≡ w [MOD v*(A*p)]) (hl : layer114 u v (A*p^b) z)
    (hs : ∀ i : ℕ, i≤2 → screen114 (base114 u v i) (A*p^d) (target114 w u v i)) :
    layer114 u v (A*p^d) w := by
  apply changeLayer116 (Nat.mul_pos hA (pow_pos hp.pos _)) (hd.trans (dvd_mul_right _ _))
    hv _ _ hz hl hs
  · intro q hq hqN
    exact (hq.dvd_mul.mp hqN).elim (fun h => dvd_mul_of_dvd_left h _)
      (fun h => dvd_mul_of_dvd_right (dvd_pow (hq.dvd_of_dvd_pow h) hb.ne') _)
  intro q hq hqN
  exact (hq.dvd_mul.mp hqN).elim (fun h => dvd_mul_of_dvd_left h _)
    (fun h => dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow h) _)

theorem down116 {u v M N z : ℕ} (hM : 0<M) (hd : pool114 u v∣M) (hm : M∣N)
    (hn : 0<N) (hl : layer114 u v N z) : layer114 u v M z := by
  have hv : 0<v := by
    apply Nat.pos_of_dvd_of_pos _ hM
    apply dvd_trans _ hd
    unfold pool114
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  apply changeLayer116 hM hd hv (fun _ _ h => h.trans hm) (K:=M) (fun _ _ h => h)
    Nat.ModEq.rfl hl
  intro i hi
  have hb := (baseDvd114 u v i).trans hd
  obtain ⟨n,hg,he⟩ := (exactScreen114 hn (fun _ _ h => h.trans (hb.trans hm))).mp
    (hl.2.1 i hi).1
  exact (exactScreen114 hM (fun _ _ h => h.trans hb)).mpr ⟨n,hg,he.of_dvd hm⟩

end Stage116
