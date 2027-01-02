import RowsReverse114

/-! The two complementary rows as one product. There is no need to divide
by a possibly even denominator. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2000000

private theorem tripleReverse114 {i j k : ℕ} (hi : i≤2) (hj : j≤2) (hk : k≤2)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    i=0 ∧ j=1 ∧ k=2 ∨ i=0 ∧ j=2 ∧ k=1 ∨ i=1 ∧ j=0 ∧ k=2 ∨
    i=1 ∧ j=2 ∧ k=0 ∨ i=2 ∧ j=0 ∧ k=1 ∨ i=2 ∧ j=1 ∧ k=0 := by omega

theorem pairReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j k m : ℕ} (hi : i≤2) (hj : j≤2) (hk : k≤2)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (hm : m∣num112 x y i) :
    let A := num112 x y j*num112 x y k
    let B := den112 x y j*den112 x y k
    (if i=1 then v*A ≡ u*B [MOD m] else m∣v*A+2*u*B) ∧
    ((if i=1 then 1 else 2)*(A-B)).gcd m=(if i=1 then u-v+(v-u) else 2*u+v).gcd m := by
  intro A B
  obtain ⟨_,_,_,_,hyi,_,_,hzi,_⟩ := row112 hx hxy hs hu hv hc he hi
  obtain ⟨_,hdj,_,_,_,_,hej,_⟩ := row112 hx hxy hs hu hv hc he hj
  obtain ⟨_,hdk,_,_,_,_,hek,_⟩ := row112 hx hxy hs hu hv hc he hk
  have hb : B≤A := Nat.mul_le_mul hdj.le hdk.le
  have hz : m∣poly112 x u v i := by rw [←hzi];exact dvd_mul_of_dvd_right hm _
  have hxA : (x+j)*(x+k)*A=(y+j)*(y+k)*B := by
    unfold A B
    rw [mul_mul_mul_comm,hej,hek,mul_mul_mul_comm]
  have hid : poly112 x u v i=u*((x+j)*(x+k))+v := by
    rcases tripleReverse114 hi hj hk hij hik hjk with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [poly112,mul_comm]
  have hf := dvd_mul_of_dvd_left hz A
  rw [hid,add_mul,mul_assoc u,hxA] at hf
  have hyt : (y+j)*(y+k)+(if i=1 then 1 else 0) ≡ (if i=1 then 0 else 2) [MOD m] := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr (hm.trans hyi)
    rw [←ZMod.natCast_eq_natCast_iff]
    rcases tripleReverse114 hi hj hk hij hik hjk with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      norm_num at hh ⊢
    · linear_combination ((y:ZMod m)+3)*hh
    · linear_combination ((y:ZMod m)+3)*hh
    · linear_combination ((y:ZMod m)+1)*hh
    · linear_combination ((y:ZMod m)+1)*hh
    · linear_combination ((y:ZMod m)-1)*hh
    · linear_combination ((y:ZMod m)-1)*hh
  have hlin := ((hyt.mul_right B).mul_left u).add_right (v*A)
  rw [add_mul,mul_add,add_right_comm] at hlin
  have hh := ((hf.modEq_zero_nat.symm.add_right _).trans hlin).symm
  have h1 := (unitReverse114 hx hxy hs hu hv hc he hi).of_dvd_right hm
  have h2 : A.Coprime m := ((separate112 hx hxy hs hi hj hij).1.symm.mul_left
    (separate112 hx hxy hs hi hk hik).1.symm).of_dvd_right hm
  by_cases h : i=1
  · simp only [h,↓reduceIte,zero_mul,mul_zero,zero_add,one_mul] at hh ⊢
    refine ⟨hh,?_⟩
    have hF : u*(A-B)+v*A ≡ u*A [MOD m] := by
      exact (hh.add_left (u*(A-B))).trans (by rw [←mul_add,Nat.sub_add_cancel hb])
    exact gcdReverse114 h1 h2 hF
  simp only [h,↓reduceIte,zero_mul,mul_zero,zero_add] at hh ⊢
  rw [mul_left_comm u 2,←mul_assoc,add_comm] at hh
  refine ⟨Nat.modEq_zero_iff_dvd.mp hh,?_⟩
  have hw : u*(2*(A-B))+0*A ≡ (2*u+v)*A [MOD m] := by
    rw [zero_mul,add_zero]
    have h3 := hh.symm.add_left (u*(2*(A-B)))
    rw [add_zero,show u*(2*(A-B))+(v*A+2*u*B)=(2*u+v)*A by
          linarith only [congrArg (fun z => 2*u*z) (Nat.sub_add_cancel hb)]] at h3
    exact h3
  simpa only [Nat.sub_zero,Nat.zero_sub,add_zero] using gcdReverse114 h1 h2 hw

end Stage114
