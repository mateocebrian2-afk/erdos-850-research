import SieveVal111

/-! Construction of an oriented trial root from the first nonzero digit. -/
namespace Stage111
set_option maxHeartbeats 2400000

theorem rootVal111 {t N z : ℕ} (ht : ¬3∣t) (hz : ¬3∣z)
    (h : t*z^2 ≡ N [MOD 3]) (k : ℕ) :
    ∃ v : ℕ, v ≡ z [MOD 3] ∧ t*v^2 ≡ N [MOD 3^(k+1)] := by
  induction k with
  | zero => exact ⟨z,Nat.ModEq.rfl,by simpa using h⟩
  | succ k ih =>
    obtain ⟨v,hv,he⟩ := ih
    have hu : ¬3∣v := fun hd => hz ((hv.dvd_iff (dvd_refl _)).mp hd)
    have hd : ¬3∣2*t*v := by
      simp only [Nat.prime_three.dvd_mul,ht,hu,or_false];decide
    have hc := Nat.prime_three.coprime_iff_not_dvd.mpr hd
    obtain ⟨l,hl,hl'⟩ := Nat.chineseRemainder (hc.pow_left (k+1+1)) (t*v^2+N) 0
    obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hl'
    have hm : u ≡ v [MOD 3^(k+1)] := by
      apply Nat.ModEq.cancel_left_of_coprime (show Nat.gcd (3^(k+1)) (2*t*v)=1 from hc.pow_left _)
      rw [show 2*t*v*v=t*v^2+t*v^2 by ring]
      exact (hl.of_dvd (pow_dvd_pow 3 (by omega : k+1≤k+1+1))).trans (he.symm.add_left _)
    refine ⟨u,(hm.of_dvd (dvd_pow_self _ (by omega : k+1≠0))).trans hv,?_⟩
    have hs : t*u^2+t*v^2 ≡ 2*t*v*u [MOD 3^(k+1+1)] := by
      rw [Nat.modEq_iff_dvd] at hm ⊢
      obtain ⟨m,hm⟩ := hm
      push_cast at hm ⊢
      have hh : (3:ℤ)^(k+1+1)∣3^(k+1)*3^(k+1) := by
        rw [←pow_add]
        exact pow_dvd_pow _ (by omega)
      apply hh.trans
      refine ⟨-(t:ℤ)*m^2,?_⟩
      linear_combination -(t:ℤ)*(v-u+3^(k+1)*m)*hm
    exact Nat.ModEq.add_right_cancel' (t*v^2) (by rw [add_comm N];exact hs.trans hl)

theorem orientedVal111 {t N w z : ℕ} (ht : ¬3∣t) (hz : ¬3∣z)
    (he : t=3^(2*w)*N+2) (h : t*z^2 ≡ N [MOD 3]) (k : ℕ) :
    ∃ Y r : ℕ, Y<3^(w+(k+1)) ∧ t*Y^2+2 ≡ t [MOD 3^(2*w+(k+1))] ∧
      3^w*z+Y=3^w*r ∧ ¬3∣r := by
  obtain ⟨v,hv,hh⟩ := rootVal111 ht hz h k
  let u := v%3^(k+1)
  have hu : u ≡ v [MOD 3^(k+1)] := Nat.mod_mod _ _
  have hu' := (hu.of_dvd (dvd_pow_self _ (by omega : k+1≠0))).trans hv
  refine ⟨3^w*u,z+u,?_,?_,by ring,?_⟩
  · rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) (by positivity)
  · have hh' := ((((hu.pow 2).mul_left t).trans hh).mul_left' (3^(2*w))).add_right 2
    rw [←pow_add,←he,show 3^(2*w)*(t*u^2)=t*(3^w*u)^2 by rw [mul_pow,←pow_mul,mul_comm w 2];ring] at hh'
    exact hh'
  unfold Nat.ModEq at hu'
  omega

/-- The first digit required to construct all the trial roots is forced
already by the first excess power of 3 in the central multiplier. -/
theorem automaticVal111 {t B w z : ℕ} (ht : ¬3∣t) (ht2 : 2≤t) (hz : ¬3∣z)
    (he : 2*B+t=t*(3^w*z)^2+2) (hb : 3^(2*w+1)∣B) (k : ℕ) :
    ∃ Y r : ℕ, Y<3^(w+(k+1)) ∧ t*Y^2+2 ≡ t [MOD 3^(2*w+(k+1))] ∧
      3^w*z+Y=3^w*r ∧ ¬3∣r := by
  have hh : 2*B+t ≡ t [MOD 3^(2*w+1)] := by
    simpa only [zero_add] using (dvd_mul_of_dvd_right hb 2).modEq_zero_nat.add_right t
  rw [he,show t*(3^w*z)^2=3^(2*w)*(t*z^2) by rw [mul_pow,←pow_mul,mul_comm w 2];ring] at hh
  have h2 : 2 ≡ t [MOD 3^(2*w)] := by
    have hu := (dvd_mul_right (3^(2*w)) (t*z^2)).zero_modEq_nat.add_right 2
    rw [zero_add] at hu
    exact hu.trans (hh.of_dvd (pow_dvd_pow _ (by omega)))
  obtain ⟨N,hN⟩ := (Nat.modEq_iff_dvd' ht2).mp h2
  have hs : t=3^(2*w)*N+2 := by omega
  have hh' : 3^(2*w)*(t*z^2)+2 ≡ 3^(2*w)*N+2 [MOD 3^(2*w)*3] := by
    rw [←hs,←pow_succ]
    exact hh
  exact orientedVal111 ht hz hs (Nat.ModEq.mul_left_cancel' (by positivity)
    (Nat.ModEq.add_right_cancel' 2 hh')) k

end Stage111
