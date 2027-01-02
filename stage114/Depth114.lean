import Stop114
import ScreenGroup114

/-! Exactness for a given candidate at a controlled depth, independent
of a logarithmic input. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2300000

theorem targetSize114 {x y u v i : ℕ} (_hx : 0<x) (hxy : x<y) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) (hi : i≤2) :
    0<target114 x u v i ∧ target114 x u v i ≤ y+i := by
  let Z := poly112 x u v i
  let c := Z.gcd v
  have hZ : 0<Z := by unfold Z poly112;split_ifs <;> positivity
  have hg : 0<c := Nat.gcd_pos_of_pos_right _ hv
  have hgt : c∣Z := Nat.gcd_dvd_left _ _
  have hn := Nat.div_pos (Nat.le_of_dvd hZ hgt) hg
  have hco : (Z/c).Coprime (v/c) := Nat.coprime_div_gcd_div_gcd hg
  have he' : v*y=u*block95 x+v*x := by rw [←he,←mul_add,Nat.sub_add_cancel hxy.le]
  have hr : v*(y+i)=(x+i)*Z := by
    unfold block95 at he'
    unfold Z
    interval_cases i <;> norm_num [poly112] <;> linarith only [he']
  refine ⟨hn,Nat.le_of_dvd (by omega) (hco.dvd_of_dvd_mul_left ?_)⟩
  refine ⟨x+i,?_⟩
  apply Nat.mul_left_cancel hg
  rw [←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),hr,←mul_assoc,
    Nat.mul_div_cancel' hgt,mul_comm]

theorem poolSize114 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v) :
    2≤pool114 u v ∧ v∣pool114 u v := by
  unfold pool114
  have hd : 0<u-v+(v-u) := by omega
  exact ⟨le_trans (show 2≤2*u+v by omega) (Nat.le_mul_of_pos_left _ (by positivity)),
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _⟩

theorem depth114 {x y u v h : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (he : v*(y-x)=u*block95 x) (hh : y+2<2^h) :
    (∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) ↔ layer114 u v ((pool114 u v)^h) x := by
  obtain ⟨hs,hvP⟩ := poolSize114 hu hv hne
  have hp := Nat.pow_le_pow_left hs h
  have hh0 : h≠0 := by rintro rfl;rw [pow_zero] at hh;omega
  have hd : pool114 u v ∣ (pool114 u v)^h := dvd_pow_self _ hh0
  constructor
  · intro hm
    exact layer114_of_match hx hxy hm hu hv hc he (by omega) hd Nat.ModEq.rfl
  intro hl i hi
  obtain ⟨ht,_,hq⟩ := hl.2.1 i hi
  have hy : x+u*block95 x/v=y := by
    rw [←he,Nat.mul_div_cancel_left _ hv,Nat.add_sub_of_le hxy.le]
  rw [hy] at hq
  obtain ⟨ht0,hty⟩ := targetSize114 hx hxy hv he hi
  have hit := stop114 ht0 (by omega) ht (pow_dvd_pow_of_dvd (baseDvd114 u v i) h) (by omega)
  exact recoverRow114 hxy he hi (hvP.trans hd) hit hq

end Stage114
