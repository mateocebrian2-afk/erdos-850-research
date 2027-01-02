import Even111

/-! A residue test on the numerator and denominator alone. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

theorem local111 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) (hsize : v≤31*u ∨ ¬y+1∣(x+1)^3) :
    ∃ p a z : ℕ, p.Prime ∧ 0<a ∧ (u-v+(v-u)).factorization p=2*a ∧
      x+1=p^a*z ∧ ¬p∣z ∧
      u*z^2+(v-u)/p^(2*a) ≡ (u-v)/p^(2*a) [MOD p] := by
  obtain ⟨p,hr,ha,hd⟩ := obstruction111 hx hxy hs hu hv hc he hsize
  obtain ⟨hp,_,hgt⟩ := hr
  let a := (x+1).factorization p
  let Z := u*(x*(x+2))+v
  have hz : 0<Z := by unfold Z;positivity
  have heq : u*(x+1)^2+v=Z+u := by unfold Z;ring
  have hvy : v*(y+1)=(x+1)*Z := by
    have hh := congrArg (v * ·) (show y-x+x=y by omega)
    dsimp only at hh
    rw [mul_add,he] at hh
    unfold block95 at hh
    unfold Z
    linarith only [hh]
  have hhigh : p^(2*a+1)∣Z := by
    have hh := congrArg (fun z : ℕ => z.factorization p) hvy
    dsimp only at hh
    rw [Nat.factorization_mul hv.ne' (by omega),Finsupp.add_apply,Nat.factorization_mul
      (by omega) hz.ne',Finsupp.add_apply] at hh
    exact (hp.pow_dvd_iff_le_factorization hz.ne').mpr (by unfold a;omega)
  obtain ⟨z,hx'⟩ : p^a∣x+1 := Nat.ordProj_dvd _ _
  have hn : ¬p∣z := by
    intro h
    apply Nat.pow_succ_factorization_not_dvd (by omega : x+1≠0) hp
    change p^(a+1)∣x+1
    rw [pow_succ,hx']
    exact mul_dvd_mul_left _ h
  have hD := (hp.pow_dvd_iff_le_factorization (by have := (cube111 hx hxy hs hu hv he).1;omega : u-v+(v-u)≠0)).mpr hd.ge
  change p^(2*a)∣u-v+(v-u) at hD
  have hu' : p^(2*a)∣u-v := by
    rcases le_total u v with h|h
    · rw [Nat.sub_eq_zero_of_le h];exact dvd_zero _
    rwa [Nat.sub_eq_zero_of_le h,add_zero] at hD
  have hv' : p^(2*a)∣v-u := by
    rcases le_total u v with h|h
    · rwa [Nat.sub_eq_zero_of_le h,zero_add] at hD
    rw [Nat.sub_eq_zero_of_le h];exact dvd_zero _
  refine ⟨p,a,z,hp,ha,hd,hx',hn,?_⟩
  apply Nat.ModEq.mul_left_cancel' (show p^(2*a)≠0 from pow_ne_zero _ hp.ne_zero)
  rw [mul_add,Nat.mul_div_cancel' hu',Nat.mul_div_cancel' hv',
    show p^(2*a)*(u*z^2)=u*(x+1)^2 by rw [hx',mul_pow,←pow_mul,mul_comm a];ring,
    show u*(x+1)^2+(v-u)=Z+(u-v) by omega,←pow_succ]
  simpa only [zero_add] using hhigh.modEq_zero_nat.add_right (u-v)

end Stage111
