import Reduce114

/-! A single lower residue fixes all three reduced numerator targets.
The denominator in each row is recovered from the same polynomial. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2300000

def base114 (u v i : ℕ) := if i=1 then u-v+(v-u) else 2*u+v
def target114 (x u v i : ℕ) :=
  poly112 x u v i / (poly112 x u v i).gcd v
def low114 (x u v i : ℕ) :=
  v / (poly112 x u v i).gcd v

theorem normalize114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i : ℕ} (hi : i≤2) :
    target114 x u v i=num112 x y i ∧ low114 x u v i=den112 x y i ∧
    supported114 (base114 u v i) (num112 x y i) := by
  obtain ⟨hd,hlt,hc',_,_,hdv,_,eq,_⟩ := row112 hx hxy hs hu hv hc he hi
  let c := v / den112 x y i
  have hc0 : 0<c := Nat.div_pos (Nat.le_of_dvd hv hdv) hd
  have hcv : c*den112 x y i=v := Nat.div_mul_cancel hdv
  have eg : (poly112 x u v i).gcd v=c := by
    conv => lhs;rw [←eq];rhs;rw [←hcv]
    rw [Nat.gcd_mul_left,hc'.symm.gcd_eq_one,mul_one]
  unfold target114 low114
  rw [eg,←eq,Nat.mul_div_cancel_left _ hc0]
  have hvc : v/c=den112 x y i := by
    conv => lhs;lhs;rw [←hcv]
    exact Nat.mul_div_cancel_left _ hc0
  refine ⟨rfl,hvc,hd.trans hlt,?_⟩
  intro p hp hpn
  obtain ⟨_,_,h1,h2⟩ := support112 hx hxy hs hu hv hc he hi hp hpn
  unfold base114
  split_ifs with h
  · exact h1 h
  exact h2 h

theorem project114 {u v M x z i : ℕ} (hv : 0<v) (hx : x ≡ z [MOD v*M]) :
    low114 x u v i=low114 z u v i ∧ target114 x u v i ≡ target114 z u v i [MOD M] := by
  have hp : poly112 x u v i ≡ poly112 z u v i [MOD v*M] := by
    unfold poly112
    split_ifs
    · exact (((hx.add_right 1).mul (hx.add_right 2)).mul_left u).add_right v
    · exact ((hx.mul (hx.add_right 2)).mul_left u).add_right v
    exact ((hx.mul (hx.add_right 1)).mul_left u).add_right v
  have he := (hp.of_dvd (dvd_mul_right v M)).gcd_eq
  let c := (poly112 z u v i).gcd v
  have hc : 0<c := Nat.gcd_pos_of_pos_right _ hv
  have hd : c∣poly112 x u v i := by unfold c;rw [←he];exact Nat.gcd_dvd_left _ _
  have hv' : c∣v := Nat.gcd_dvd_right _ _
  unfold low114 target114
  rw [he]
  refine ⟨rfl,?_⟩
  apply Nat.ModEq.mul_left_cancel' hc.ne'
  rw [Nat.mul_div_cancel' hd,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact hp.of_dvd (Nat.mul_dvd_mul hv' (dvd_refl M))

end Stage114
