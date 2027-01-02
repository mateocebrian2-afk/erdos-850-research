import Contrast113

/-! The product of the two quadratic signs at 3 and 5, represented
modulo 4. The table extends by zero to nonunits. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113

set_option maxHeartbeats 800000

def signMix114 (n : ℕ) : ℕ :=
  match n%15 with
  | 1 | 2 | 4 | 8 => 1
  | 7 | 11 | 13 | 14 => 3
  | _ => 0

theorem multMix114 (n m : ℕ) :
    signMix114 (n*m) ≡ signMix114 n * signMix114 m [MOD 4] := by
  have hh : ∀ i j : Fin 15, signMix114 (i.val*j.val) ≡
      signMix114 i.val * signMix114 j.val [MOD 4] := by decide
  have h := hh ⟨n%15,by omega⟩ ⟨m%15,by omega⟩
  have hm : signMix114 (n*m)=signMix114 (n%15*(m%15)) := by
    unfold signMix114
    rw [←Nat.mul_mod]
  rw [hm]
  simpa only [signMix114,Nat.mod_mod] using h

theorem totalMix114 {n : ℕ} (hn : 0<n)
    (h : ∀ p : ℕ, p.Prime → p∣n → p ≡ signMix114 p [MOD 4]) :
    n ≡ signMix114 n [MOD 4] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n=1
    · subst n;decide
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd hn1
    have hk0 := Nat.pos_of_mul_pos_left (show 0<p*k by omega)
    have hlt : k<n := by rw [hk];exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hk0)
    have hd : k∣n := by rw [hk];exact dvd_mul_left _ _
    have hi := ih k hlt hk0 (fun q hq h' => h q hq (h'.trans hd))
    rw [hk]
    exact ((h p hp ⟨k,hk⟩).mul hi).trans (multMix114 p k).symm

theorem transferMix114 {n d : ℕ} (hn : 0<n) (hd : 0<d)
    (h15 : n ≡ d [MOD 15]) (h4 : ¬n ≡ d [MOD 4]) :
    ∃ p : ℕ, p.Prime ∧ p∣n*d ∧ ¬p ≡ signMix114 p [MOD 4] := by
  by_contra! h
  have h1 := totalMix114 hn (fun p hp h' => h p hp (dvd_mul_of_dvd_left h' d))
  have h2 := totalMix114 hd (fun p hp h' => h p hp (dvd_mul_of_dvd_right h' n))
  have e : signMix114 n = signMix114 d := by
    unfold signMix114
    rw [show n%15=d%15 from h15]
  rw [e] at h1
  exact h4 (h1.trans h2.symm)

end Stage114
