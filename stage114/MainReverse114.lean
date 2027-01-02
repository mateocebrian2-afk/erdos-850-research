import DichotomyReverse114

/-! A prime power forced for every match. Each complementary ratio
and their product fails to be the identity at this same modulus. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2000000

private theorem failReverse114 {A B M c T : ℕ} (hle : B≤A)
    (h : (c*(A-B)).gcd M=T.gcd M) (hn : ¬M∣T) : ¬ A ≡ B [MOD M] := by
  intro he
  have hd := (Nat.modEq_iff_dvd' hle).mp he.symm
  rw [Nat.gcd_eq_right (dvd_mul_of_dvd_right hd c)] at h
  exact hn (h ▸ Nat.gcd_dvd_left T M)

theorem powerReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ i p a : ℕ, i≤2 ∧ p.Prime ∧ 0<a ∧ p^(a+1)∣num112 x y i ∧ ¬p∣u ∧
      p^a∣(if i=1 then u-v+(v-u) else 2*u+v) ∧
      ¬p^(a+1)∣(if i=1 then u-v+(v-u) else 2*u+v) := by
  obtain ⟨i,hi,hnd⟩ := activeReverse114 hx hxy hs hu hv hc he
  let T := if i=1 then u-v+(v-u) else 2*u+v
  have ht : T≠0 := by intro h;exact hnd (show num112 x y i∣T by rw [h];exact dvd_zero _)
  have hn : num112 x y i≠0 := by
    obtain ⟨hd,hlt,_⟩ := row112 hx hxy hs hu hv hc he hi
    exact (hd.trans hlt).ne'
  obtain ⟨p,hp,hgt⟩ : ∃ p : ℕ, p.Prime ∧ T.factorization p<(num112 x y i).factorization p := by
    by_contra! h
    exact hnd ((Nat.factorization_prime_le_iff_dvd hn ht).mp h)
  have hpn := (hp.dvd_iff_one_le_factorization hn).mpr (by omega)
  have hsup := support112 hx hxy hs hu hv hc he hi hp hpn
  have hpt : p∣T := by
    unfold T
    split_ifs with h
    · exact hsup.2.2.1 h
    exact hsup.2.2.2 h
  have hpu : ¬p∣u := by
    intro h
    have hh := Nat.dvd_gcd h hpn
    rw [(unitReverse114 hx hxy hs hu hv hc he hi).gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  exact ⟨i,p,T.factorization p,hi,hp,hp.factorization_pos_of_dvd ht hpt,
    (hp.pow_dvd_iff_le_factorization hn).mpr hgt,hpu,Nat.ordProj_dvd _ _,
    Nat.pow_succ_factorization_not_dvd ht hp⟩

theorem mainReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ i p a : ℕ, i≤2 ∧ p.Prime ∧ 0<a ∧ p^(a+1)∣num112 x y i ∧ ¬p∣u ∧
      p^a∣(if i=1 then u-v+(v-u) else 2*u+v) ∧
      ¬p^(a+1)∣(if i=1 then u-v+(v-u) else 2*u+v) ∧
      (∀ j : ℕ, j≤2 → i≠j → num112 x y j ≡ den112 x y j [MOD u] ∧
          ¬num112 x y j ≡ den112 x y j [MOD p^(a+1)]) ∧
      ∀ j k : ℕ, j≤2 → k≤2 → i≠j → i≠k → j≠k →
        num112 x y j*num112 x y k ≡ den112 x y j*den112 x y k [MOD u] ∧
        ¬num112 x y j*num112 x y k ≡ den112 x y j*den112 x y k [MOD p^(a+1)] := by
  obtain ⟨i,p,a,hi,hp,ha,hmi,hpu,h1,h2⟩ := powerReverse114 hx hxy hs hu hv hc he
  refine ⟨i,p,a,hi,hp,ha,hmi,hpu,h1,h2,?_,?_⟩
  · intro j hj hij
    obtain ⟨_,hdj,_,_,_,_,_,_,hmj⟩ := row112 hx hxy hs hu hv hc he hj
    refine ⟨hmj,?_⟩
    intro h
    have hd := (Nat.modEq_iff_dvd' hdj.le).mp h.symm
    have hF : p^(a+1)∣formReverse114 i j (num112 x y j) (den112 x y j) := by
      unfold formReverse114
      split_ifs
      · exact dvd_pow hd (by decide)
      · exact dvd_mul_of_dvd_left hd _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) _
    have ht := (rowsReverse114 hx hxy hs hu hv hc he hi hj hij hmi).2
    rw [Nat.gcd_eq_right hF] at ht
    exact h2 (ht ▸ Nat.gcd_dvd_left _ _)
  intro j k hj hk hij hik hjk
  obtain ⟨_,hdj,_,_,_,_,_,_,hmj⟩ := row112 hx hxy hs hu hv hc he hj
  obtain ⟨_,hdk,_,_,_,_,_,_,hmk⟩ := row112 hx hxy hs hu hv hc he hk
  exact ⟨hmj.mul hmk,failReverse114 (Nat.mul_le_mul hdj.le hdk.le)
    (pairReverse114 hx hxy hs hu hv hc he hi hj hk hij hik hjk hmi).2 h2⟩

end Stage114
