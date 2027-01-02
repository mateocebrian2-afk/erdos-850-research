import SecantReverse114

/-! Any vertical group realizing a complementary ratio, even via one
coordinate of a product, has cardinal divisible by the forced prime.
The assertion also applies to the product of the two ratios. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2000000

def annihilatorReverse114 (p m A B : ℕ) :=
  ∀ f : ℕ, A^f ≡ B^f [MOD m] → p∣f

theorem cardReverse114 {ι G H : Type*} [Group G] [Group H]
    {p m A B : ℕ} (h : annihilatorReverse114 p m A B)
    {x : ι → G} {y : ι → H} {z : H} (hz : z ∈ verticalGroup114 x y)
    (ρ : H →* ZMod m) (hr : ρ z * (B : ZMod m) = (A : ZMod m)) :
    p∣Nat.card (verticalGroup114 x y) := by
  let V := verticalGroup114 x y
  let w : V := ⟨z,hz⟩
  have hw : z^(Nat.card V) = 1 := by
    change V.subtype w ^ Nat.card V = 1
    rw [←map_pow,pow_card_eq_one',map_one]
  apply h
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,←hr,mul_pow,←map_pow,hw,map_one,one_mul]

theorem verticalReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ i p a : ℕ, i≤2 ∧ p.Prime ∧ 0<a ∧ p^(a+1)∣num112 x y i ∧ ¬p∣u ∧
      p^a∣(if i=1 then u-v+(v-u) else 2*u+v) ∧
      ¬p^(a+1)∣(if i=1 then u-v+(v-u) else 2*u+v) ∧
      (∀ j : ℕ, j≤2 → i≠j → num112 x y j ≡ den112 x y j [MOD u] ∧
          annihilatorReverse114 p (p^(a+1)) (num112 x y j) (den112 x y j)) ∧
      ∀ j k : ℕ, j≤2 → k≤2 → i≠j → i≠k → j≠k →
        num112 x y j*num112 x y k ≡ den112 x y j*den112 x y k [MOD u] ∧
        annihilatorReverse114 p (p^(a+1)) (num112 x y j*num112 x y k)
          (den112 x y j*den112 x y k) := by
  obtain ⟨i,p,a,hi,hp,ha,hmi,hpu,h1,h2,hrow,hpair⟩ := mainReverse114 hx hxy hs hu hv hc he
  have hpi : p∣num112 x y i := (dvd_pow_self _ (Nat.succ_ne_zero a)).trans hmi
  have hpn {j : ℕ} (hj : j≤2) (hij : i≠j) : ¬p∣num112 x y j := by
    intro h
    have hh := Nat.dvd_gcd hpi h
    rw [(separate112 hx hxy hs hi hj hij).1.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hlow {j : ℕ} (hj : j≤2) (hij : i≠j) (hp2 : p≠2) :
      num112 x y j ≡ den112 x y j [MOD p] :=
    crossRow112 hx hxy hs hu hv hc he hj hi hij.symm hp hp2 (dvd_mul_of_dvd_left hpi _)
  refine ⟨i,p,a,hi,hp,ha,hmi,hpu,h1,h2,?_,?_⟩
  · intro j hj hij
    obtain ⟨hsj,hbad⟩ := hrow j hj hij
    refine ⟨hsj,fun f hf => killReverse114 hp (Nat.succ_pos a) (hpn hj hij) ?_ hbad hf⟩
    exact or_iff_not_imp_left.mpr (hlow hj hij)
  intro j k hj hk hij hik hjk
  obtain ⟨hsk,hbad⟩ := hpair j k hj hk hij hik hjk
  have hnk : ¬p∣num112 x y j*num112 x y k :=
    fun h => (hp.dvd_mul.mp h).elim (hpn hj hij) (hpn hk hik)
  refine ⟨hsk,fun f hf => killReverse114 hp (Nat.succ_pos a) hnk ?_ hbad hf⟩
  exact or_iff_not_imp_left.mpr fun h => (hlow hj hij h).mul (hlow hk hik h)

end Stage114
