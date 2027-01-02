import Packet116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def passes116 (u v C : ℕ) :=
  ∀ h : ℕ, 0<h → ∃ z : ℕ, layer114 u v ((pool114 u v)^h*C) z

theorem propagate116 {u v W L p : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W) (hs : supported114 W L)
    (hp : p.Prime) (hd : p∣W) (hb : p^(threshold116 u v W p)∣L)
    (hl : passes116 u v L) : passes116 u v (L*p) := by
  intro h hh
  let P := pool114 u v
  let M := P^h*outside116 L p
  let A := P*outside116 W p
  let e := L.factorization p
  have hp0 : 0<P := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  obtain ⟨ha,hpa,hm,hdiv,he⟩ := outsideSpec116 (h:=h) hp0 hw hco hs hp hd
  change M*p^e=P^h*L at he
  let k := h+(precision116 u v M+2)
  have hk : 0<k := Nat.add_pos_left hh _
  obtain ⟨z,hz⟩ := hl k hk
  have h1 : P^(precision116 u v M+2)∣P^k*L :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_add_left _ _)) _
  have h2 : M*p^(capLift116 u v A p)∣P^k*L := by
    have hbe : threshold116 u v W p ≤ e := (hp.pow_dvd_iff_le_factorization hs.1.ne').mp hb
    apply dvd_trans (Nat.mul_dvd_mul (dvd_refl M) (pow_dvd_pow p hbe))
    rw [he]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ (Nat.le_add_right h _)) (dvd_refl _)
  have hdm : P∣M := dvd_mul_of_dvd_left (dvd_pow_self _ hh.ne') _
  rcases raise116 hu hv hc hne ha (dvd_mul_right _ _) hp hpa hm hdm hdiv
      (Nat.mul_pos (pow_pos hp0 k) hs.1) h1 h2 hz with ht|ht
  · obtain ⟨_,_,hx⟩ := ht
    obtain ⟨w,_,hw'⟩ := (allDepth114 hu hv hc (recover114 hu hv hc hne hx)).2
      (P^h*(L*p)) (Nat.mul_pos (pow_pos hp0 _) (Nat.mul_pos hs.1 hp.pos))
      (dvd_mul_of_dvd_left (dvd_pow_self _ hh.ne') _)
    exact ⟨w,hw'⟩
  have ht' := ht (e+1)
  rw [pow_succ,←mul_assoc,he,mul_assoc] at ht'
  exact ⟨z,ht'⟩

end Stage116
