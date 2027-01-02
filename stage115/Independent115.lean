import MainWide115
import Pass115
import Mathlib.FieldTheory.Finite.Basic

/-! The second example admits central representatives multiplicatively
independent of D, with both prime exponents arbitrarily large. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem independent115 {j e a b : ℕ} (he : 0<e) (ha : 0<a) :
    (34668544^j*2^e)^a ≠ (34668544:ℕ)^b := by
  intro hh
  rw [mul_pow,←pow_mul,←pow_mul] at hh
  have hp := pow_pos (by decide : 0<(34668544:ℕ)) (j*a)
  have hlt : j*a<b := by
    by_contra! h
    have hg := Nat.pow_le_pow_right (by decide : 0<(34668544:ℕ)) h
    rw [←hh] at hg
    exact (Nat.one_lt_pow (Nat.mul_pos he ha).ne' (by decide : 1<(2:ℕ))).not_ge
      (Nat.le_of_mul_le_mul_left (by rw [mul_one];exact hg) hp)
  have h : 2^(e*a)=(34668544:ℕ)^(b-j*a) := by
    apply Nat.mul_left_cancel hp
    rw [hh,←pow_add,Nat.add_sub_of_le hlt.le]
  have hd : 23 ∣ 2^(e*a) := by
    rw [h]
    exact (show 23∣34668544 by decide).trans (dvd_pow_self _ (by omega))
  exact (show ¬23∣2 by decide) ((show Nat.Prime 23 by decide).dvd_of_dvd_pow hd)

theorem shift115 {h j : ℕ} (hj : h≤j) :
    ∃ e : ℕ, 0<e ∧ 34668544^j*2^e ≡ 34668544^j [MOD (pool114 34668545 1)^h] := by
  let m := 2403816059502595^h
  have hm : 0<m := pow_pos (by decide) _
  have h2 : Nat.Coprime 2 m := Nat.Coprime.pow_right h (by decide)
  refine ⟨m.totient,Nat.totient_pos.mpr hm,?_⟩
  have he := (Nat.ModEq.pow_totient h2).mul_left' (34668544^j)
  rw [mul_one] at he
  apply he.of_dvd
  rw [show pool114 34668545 1=34668544*2403816059502595 by decide,mul_pow]
  exact Nat.mul_dvd_mul (pow_dvd_pow _ hj) (dvd_refl _)

theorem wideIndependent115 (h B : ℕ) (hh : 0<h) :
    let M := (pool114 34668545 1)^h
    ∃ x i j k e : ℕ, B ≤ i ∧ B≤j ∧ B≤k ∧ 0<e ∧
      53^i ≡ poly112 x 34668545 1 0 [MOD M] ∧
      34668544^j*2^e ≡ poly112 x 34668545 1 1 [MOD M] ∧
      1308247^k ≡ poly112 x 34668545 1 2 [MOD M] ∧
      (∀ a b : ℕ, 0<a → (34668544^j*2^e)^a ≠ 34668544^b) ∧
      layer114 34668545 1 M x := by
  intro M
  obtain ⟨x,i,j,k,hi,hj,hk,h0,h1,h2,hp,hq,hr⟩ := mainWide115 h (B+h)
  obtain ⟨e,he,hsh⟩ := shift115 (show h≤j by omega)
  refine ⟨x,i,j,k,e,by omega,by omega,by omega,he,h0,hsh.trans h1,h2,
    fun a b ha => independent115 he ha,?_⟩
  exact powerPass115 (pow_pos (by decide) _) (dvd_pow_self _ hh.ne')
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hp (pow_dvd_pow_of_dvd hq 2) hr (by omega) (by omega) (by omega) h0 h1 h2

end Stage115
