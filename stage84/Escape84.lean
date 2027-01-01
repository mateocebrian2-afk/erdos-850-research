import Nonzero84

namespace Stage84
set_option maxHeartbeats 1300000

private theorem powers84 {M l : ℕ} [Fact l.Prime] (hl : l-1 ∣ M)
    {x : ZMod l} (hx : x≠0) : x^M=1 := by
  obtain ⟨j,hj⟩ := hl
  rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]

private theorem units84 {l : ℕ} (h5 : 5≤l) :
    (2:ZMod l)≠0 ∧ (3:ZMod l)≠0 := by
  constructor
  · exact_mod_cast small84 (by decide : 0<2) (by omega : 2<l)
  · exact_mod_cast small84 (by decide : 0<3) (by omega : 3<l)

private theorem diff84 {M l : ℕ} [Fact l.Prime] (h13 : ¬ 13∣M)
    (h5 : 5≤l) (hl : l-1∣M) : (3:ZMod l)^13-1≠0 := by
  obtain ⟨h2,h3⟩ := units84 h5
  intro hz
  have hd := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp hz)
  rcases (show Nat.Prime 13 by decide).eq_one_or_self_of_dvd _ hd with h|h
  · have H := orderOf_eq_one_iff.mp h
    exact h2 (by linear_combination H)
  · have hM := orderOf_dvd_of_pow_eq_one (powers84 hl h3)
    rw [h] at hM
    exact h13 hM

/-- At U = 10 and y = 1 the bracket is 3^13 - 1. Its vanishing
    would force the order of 3 to divide both 13 and M. -/
theorem escapeField84 {M l : ℕ} [Fact l.Prime] (h13 : ¬ 13∣M)
    (h5 : 5≤l) (hl : l-1∣M) :
    (3:ZMod l)^10*(1+2^1*(1:ZMod l)^6)^3-1≠0 := by
  rw [one_pow,pow_one,mul_one,show (1:ZMod l)+2=3 by norm_num,←pow_add]
  exact diff84 h13 h5 hl

/-- The projective field tests admit a witness for every D. -/
theorem escape84 {M : ℕ} (h13 : ¬ 13∣M) (D : ℕ) :
    Good84 M 1 D 0 0 10 := by
  intro l hp h5 _ hl
  letI : Fact l.Prime := ⟨hp⟩
  refine ⟨1,one_ne_zero,?_,escapeField84 h13 h5 hl,by simp⟩
  rw [one_pow,pow_one,mul_one,show (1:ZMod l)+2=3 by norm_num]
  exact (units84 h5).2

/-- All the filters on U, including the final restriction when U ≡ 4
    modulo 8, admit this row. It is outside the small-gcd search. -/
theorem escapeRow84 {M : ℕ} (hm : 10<M) (h13 : ¬ 13∣M) :
    ∃ B R U : ℕ, B<M/6 ∧ R<M/6 ∧ U<M ∧ U%2=0 ∧ U%3≠0 ∧
      U%8≠6 ∧ U%8≠4 ∧ Good84 M 1 1 B R U := by
  exact ⟨0,0,10,by omega,by omega,hm,by decide,by decide,by decide,
    by decide,escape84 h13 1⟩

/-- Even the two original equations modulo every such prime admit
    unit witnesses at the same exponents. The residues x,y model p,q
    in the field only. This gives no solution over the integers. -/
theorem rawEscape84 {M l : ℕ} [Fact l.Prime] (h13 : ¬ 13∣M)
    (h5 : 5≤l) (hl : l-1∣M) (n k : ℕ) :
    ∃ x y : ZMod l, x≠0 ∧ y≠0 ∧ 2^(M+1)*x^M+1=3*y ∧
      2^3*x^(M*n+1)+1=3^(M*k+13)*y^3 := by
  obtain ⟨h2,h3⟩ := units84 h5
  let x := ((3:ZMod l)^13-1)/2^3
  have hx : x≠0 := div_ne_zero (diff84 h13 h5 hl) (pow_ne_zero _ h2)
  refine ⟨x,1,hx,one_ne_zero,?_,?_⟩
  · rw [pow_succ,powers84 hl h2,powers84 hl hx]
    norm_num
  have h8 : (2:ZMod l)^3*x = 3^13-1 := mul_div_cancel₀ _ (pow_ne_zero _ h2)
  rw [one_pow,mul_one,pow_succ x,pow_mul,powers84 hl hx,one_pow,one_mul,
      h8,sub_add_cancel,pow_add,pow_mul,powers84 hl h3,one_pow,one_mul]

end Stage84
#print axioms Stage84.escapeField84
#print axioms Stage84.escape84
#print axioms Stage84.escapeRow84
#print axioms Stage84.rawEscape84
