import MainOdd108

/-! The absence of unchanged odd endpoint primes forces a thin common base. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2000000

private theorem sq5 {t : ℕ} : t^2%5=0 ∨ t^2%5=1 ∨ t^2%5=4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt t (by decide : 0<5)
  generalize t%5=z at *
  interval_cases z <;> decide

theorem nonsquareOdd109 {x K B w : ℕ} (hw : K=w^2) (hk : ¬5∣K)
    (hb : ¬5∣B) (he : 2*B+K=(K+2)*(x+1)^2)
    (hn : ∀ p : ℕ, p.Prime → p≠2 → p∣x*(x+2) → p∣K+3) :
    B%5=2 ∨ B%5=3 := by
  have hh : (x+1)^2=x*(x+2)+1 := by ring
  have hk' : K%5=1 ∨ K%5=4 := by have := sq5 (t:=w);omega
  have hf : ¬5∣x*(x+2) := fun h => by
    have := hn _ Nat.prime_five (by decide) h
    omega
  have hs : (x+1)^2%5=0 ∨ (x+1)^2%5=4 := by have := sq5 (t:=x+1);omega
  have he' := congrArg (·%5) he
  dsimp only at he'
  rw [Nat.add_mod,Nat.mul_mod 2 B,Nat.mul_mod (K+2),Nat.add_mod K] at he'
  rcases hs with hs|hs <;> rcases hk' with hk'|hk' <;> rw [hs,hk'] at he' <;> omega

theorem thinOdd109 {x q a b K : ℕ} (hq : 1<q) (hk : K=q^a)
    (he : 2*q^b+K=(K+2)*(x+1)^2) (h3 : K%3=1)
    (hb : q^b%5=2 ∨ q^b%5=3)
    (hn : ∀ p : ℕ, p.Prime → p≠2 → p∣x*(x+2) → p∣K+3) :
    Odd b ∧ (q%5=2 ∨ q%5=3) ∧ ∃ u : ℕ, q=3*2^u+1 := by
  have hbo : Odd b := by
    rcases Nat.even_or_odd b with ⟨m,rfl⟩|h
    · have h := sq5 (t:=q^m)
      rw [←pow_mul,show m*2=m+m by omega] at h
      omega
    exact h
  have hq5 : q%5=2 ∨ q%5=3 := by
    by_contra hf
    have hs : q^2 ≡ 0 [MOD 5] ∨ q^2 ≡ 1 [MOD 5] := by
      unfold Nat.ModEq
      rw [Nat.pow_mod]
      have h := Nat.mod_lt q (by decide : 0<5)
      generalize q%5=z at *
      interval_cases z <;> first | decide | omega
    have h : (q^b)^2%5=0 ∨ (q^b)^2%5=1 := by
      rw [←pow_mul,mul_comm,pow_mul]
      rcases hs with h|h
      · left;simpa [Nat.ModEq,zero_pow hbo.pos.ne'] using h.pow b
      right;simpa [Nat.ModEq] using h.pow b
    rw [Nat.pow_mod] at h
    rcases hb with hb|hb <;> rw [hb] at h <;> norm_num at h
  refine ⟨hbo,hq5,?_⟩
  have hd : 3∣K+2 := by omega
  have hb3 := hd.trans (dvd_mul_right _ ((x+1)^2))
  rw [←he] at hb3
  have hq3 : q ≡ 1 [MOD 3] := by
    obtain ⟨m,hm⟩ := hbo
    have h : q^2 ≡ 1 [MOD 3] := by
      have hf : ¬3∣q := by intro hf;have := dvd_pow hf (show b≠0 by omega);omega
      unfold Nat.ModEq
      rw [Nat.pow_mod]
      rw [Nat.dvd_iff_mod_eq_zero] at hf
      have h := Nat.mod_lt q (by decide : 0<3)
      generalize q%3=z at *
      interval_cases z <;> first | decide | omega
    have hh := (h.pow m).mul_right q
    rw [one_pow,one_mul,←pow_mul,←pow_succ,←hm] at hh
    unfold Nat.ModEq at *
    omega
  have hm : 3∣q-1 := (Nat.modEq_iff_dvd' hq.le).mp hq3.symm
  obtain ⟨m,hm⟩ := hm
  have hqq : q ≡ 1 [MOD 3*m] := (Nat.modEq_iff_dvd' hq.le).mpr (by rw [hm]) |>.symm
  have hkm := hqq.pow a
  have hbm := hqq.pow b
  rw [←hk,one_pow] at hkm
  rw [one_pow] at hbm
  have hhm : 3*m ∣ 3*(x*(x+2)) := by
    have h := ((hbm.mul_left 2).add hkm).symm.trans
      (he ▸ ((hkm.add_right 2).mul_right ((x+1)^2)) :
        2*q^b+K ≡ (1+2)*(x+1)^2 [MOD 3*m])
    rw [show (1+2)*(x+1)^2=2*1+1+3*(x*(x+2)) by ring] at h
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp h
  have hmh := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) hhm
  by_cases hm1 : m=1
  · exact ⟨0,by norm_num;omega⟩
  obtain ⟨u,_,hu⟩ := pureSupport98 (p:=2) (by omega : 1<m) (by
    intro p hp hpm
    by_contra hp2
    have hp4 : p∣4 := ((hkm.add_right 3).dvd_iff
      (hpm.trans (dvd_mul_left _ 3))).mp (hn p hp hp2 (hpm.trans hmh))
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p∣2^2 from hp4))))
  exact ⟨u,by omega⟩

end Stage109
