import Size113

/-! The only external input is the integer form of the rational
logarithmic gap estimate documented in README_ETAPA113.md. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

def logInput113 : Prop :=
  ∀ E a b c d X m : ℕ, 0<E → 0<a → 0<b → 0<c → 0<d → 0<X → 0<m →
    (∀ p : ℕ, p.Prime → (p∣a ∨ p∣b) → p∣E) →
    c≤E → d≤E → a<2^m → b<2^m →
    b*c<a*d → X*(a*d)<(X+2)*(b*c) →
    Nat.log 2 X ≤ 1 + weight113 E * (2+Nat.log 2 m)

theorem close113 {x y a b c d : ℕ} (_hx : 0<x) (hxy : x<y)
    (hc : 0<c) (hd : 0<d) (ha : x*a=y*c) (hb : (x+2)*b=(y+2)*d) :
    b*c<a*d ∧ x*(a*d)<(x+2)*(b*c) := by
  have hh : x*(a*d)=y*(c*d) := by rw [←mul_assoc,ha,mul_assoc]
  have hi : (x+2)*(b*c)=(y+2)*(c*d) := by rw [←mul_assoc,hb,mul_assoc,mul_comm d]
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=(x+2)*x)
    have h := Nat.mul_lt_mul_of_pos_right hxy (Nat.mul_pos hc hd)
    linarith only [h,congrArg (fun z => x*z) hi,congrArg (fun z => (x+2)*z) hh]
  rw [hh,hi]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hc hd)

theorem height113 (hlog : logInput113) {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    y+2 < 2^bits113 (2*u+v) := by
  let E := 2*u+v
  let m := 3*(Nat.log 2 x+2)+Nat.log 2 E+1
  have hsize : y+2<2^m := estimate113 hx hxy hu hv he
  obtain ⟨h0,h0',_,_,hy0,hv0,he0,_⟩ := row112 hx hxy hs hu hv hc he (i:=0) (by decide)
  obtain ⟨h2,h2',_,_,hy2,hv2,he2,_⟩ := row112 hx hxy hs hu hv hc he (i:=2) (by decide)
  have hc0 := Nat.le_of_dvd hv hv0
  have hc2 := Nat.le_of_dvd hv hv2
  have ha := Nat.le_of_dvd (show 0<y+0 by omega) hy0
  have hb := Nat.le_of_dvd (show 0<y+2 by omega) hy2
  obtain ⟨hp,hq⟩ := close113 hx hxy h0 h2 he0 he2
  have hsupp (p : ℕ) (hpp : p.Prime) (hf : p∣num112 x y 0 ∨ p∣num112 x y 2) : p∣E := by
    rcases hf with h|h
    · exact (support112 hx hxy hs hu hv hc he (i:=0) (by decide) hpp h).2.2.2 (by decide)
    exact (support112 hx hxy hs hu hv hc he (i:=2) (by decide) hpp h).2.2.2 (by decide)
  have hh := hlog E _ _ _ _ x m (by unfold E;omega) (by omega) (by omega) h0 h2 hx
    (by unfold m;omega) hsupp (by unfold E;omega) (by unfold E;omega) (by omega) (by omega) hp hq
  have hbound : m≤scale113 E*(2+Nat.log 2 m) := by
    have hm : m=3*(Nat.log 2 x+2)+Nat.log 2 E+1 := rfl
    unfold scale113
    linarith only [hh,hm,Nat.zero_le (Nat.log 2 E),Nat.zero_le (Nat.log 2 m),
      Nat.zero_le (Nat.log 2 E * Nat.log 2 m)]
  exact hsize.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (invert113 (show 0<m by unfold m;omega) hbound))

end Stage113
