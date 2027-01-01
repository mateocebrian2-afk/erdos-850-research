import Finitud850

namespace Stage83
open Cubic850
set_option maxHeartbeats 2200000

/-- Auxiliary primes may coincide with either p or q. The witness y and
    the expression 1 + 2^A y^6 are both allowed to vanish. -/
def Local83 (M A D R U : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → 5≤l → l≤500000 → l-1 ∣ M →
    ∃ y : ZMod l, (3^U*(1+2^A*y^6)^3-1)^6 = 2^(6*R)*y^(6*D)

def Check83 (M : ℕ) : Prop :=
  ∀ A D R U : ℕ, (A=1 ∨ A=5) → D<M/6 → R<M/6 → U<M →
    D%2=1 → D%3≠0 → U%2=0 → U%3≠0 → Local83 M A D R U → U%8=6

private theorem reducePow83 {l M : ℕ} [Fact l.Prime] {x : ZMod l}
    (hx : x≠0) (hl : l-1 ∣ M) (n : ℕ) : x^(n%M)=x^n := by
  obtain ⟨j,hj⟩ := hl
  have H : x^M=1 := by rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]
  calc
    x^(n%M) = x^(n%M+M*(n/M)) := by rw [pow_add,pow_mul,H,one_pow,mul_one]
    _ = x^n := by rw [Nat.mod_add_div]

private theorem reduceSix83 {l M : ℕ} [Fact l.Prime] {x : ZMod l}
    (hx : x≠0) (hl : l-1 ∣ M) (h6 : 6 ∣ M) (n : ℕ) :
    x^(6*(n%(M/6)))=x^(6*n) := by
  have h : 6*(n%(M/6)) = 6*n % M := by
    conv => rhs; rw [←Nat.mul_div_cancel' h6]
    rw [Nat.mul_mod_mul_left]
  rw [h,reducePow83 hx hl]

private theorem nonzero83 {l n : ℕ} (hn : 0<n) (hlt : n<l) : (n:ZMod l) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn hlt

/-- Reduction keeps the same witness. In the zero case the oddness
    of D prevents the reduced exponent from becoming zero. -/
theorem reduceField83 {M A D R U l : ℕ} [Fact l.Prime] (hl5 : 5≤l)
    (hdM : 36∣M) (hl : l-1 ∣ M) (hod : D%2=1) (y : ZMod l)
    (hy : (3^U*(1+2^A*y^6)^3-1)^6 = 2^(6*R)*y^(6*D)) :
    (3^(U%M)*(1+2^A*y^6)^3-1)^6 = 2^(6*(R%(M/6)))*y^(6*(D%(M/6))) := by
  have h6 : 6 ∣ M := by omega
  have h2 : (2:ZMod l)≠0 := by
    exact_mod_cast nonzero83 (by decide : 0<2) (by omega : 2<l)
  have h3 : (3:ZMod l)≠0 := by
    exact_mod_cast nonzero83 (by decide : 0<3) (by omega : 3<l)
  have hyD : y^(6*(D%(M/6))) = y^(6*D) := by
    by_cases h0 : y=0
    · have hodd : D%(M/6)%2=1 := (Nat.mod_mod_of_dvd D (show 2∣M/6 by omega)).trans hod
      rw [h0,zero_pow (by omega : 6*(D%(M/6))≠0),zero_pow (by omega : 6*D≠0)]
    · exact reduceSix83 h0 hl h6 D
  rw [reducePow83 h3 hl,reduceSix83 h2 hl h6,hyD,hy]

-- Positivity matches applyCheck83, although reduction alone also works at M = 0.
set_option linter.unusedVariables false in
/-- Passing to a smaller modulus also restricts the auxiliary primes. -/
theorem reduceLocal83 {M N A D R U : ℕ} (hm : 0<M) (hdM : 36∣M)
    (hmn : M∣N) (hod : D%2=1) (hl : Local83 N A D R U) :
    Local83 M A (D%(M/6)) (R%(M/6)) (U%M) := by
  intro l hp h5 hmax hdiv
  letI : Fact l.Prime := ⟨hp⟩
  obtain ⟨y,hy⟩ := hl l hp h5 hmax (hdiv.trans hmn)
  exact ⟨y,reduceField83 h5 hdM hdiv hod y hy⟩

/-- The unreduced exponent c + (M-1)(a/6)d represents c - (a/6)d.
    Only powers of 2 are inverted, even when p or q vanishes modulo l. -/
theorem normalized83 {p q a c d t r M : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850) (hm : 0<M) (hdM : 36∣M) :
    Local83 M (a%6) (d%(M/6)) ((c+(M-1)*((a/6)*d))%(M/6)) ((t-3)%M) := by
  obtain ⟨hp,hq,h5,h11,ha,hc,hb,hb0,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨hr1,hod,_⟩ := algebraic_reduction hp hq h5 h11 ha hc hb hb0
    (by omega) hr (by omega) hu ho hx hy
  rw [hr1,pow_one,add_comm] at hx
  intro l hl hl5 hlmax hdiv
  letI : Fact l.Prime := ⟨hl⟩
  have h2 : (2:ZMod l)≠0 := by
    exact_mod_cast nonzero83 (by decide : 0<2) (by omega : 2<l)
  let y := (2:ZMod l)^(a/6)*p
  have hx' : (1:ZMod l)+2^a*(p:ZMod l)^6=3*q := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) hx
  have hX : 1+2^(a%6)*y^6=3*q := by
    unfold y
    rw [mul_pow,←pow_mul,←mul_assoc,←pow_add,mul_comm (a/6),Nat.mod_add_div]
    exact hx'
  refine ⟨y,reduceField83 hl5 hdM hdiv (Nat.odd_iff.mp hod) y ?_⟩
  have hY : (2:ZMod l)^c*p^d+1=3^t*(q:ZMod l)^3 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) hy
  rw [hX,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : 3≤t),
    ←hY,add_sub_cancel_right,mul_comm 6 d,mul_comm 6 _,pow_mul,pow_mul,←mul_pow]
  have hM : (2:ZMod l)^M=1 := by
    obtain ⟨j,hj⟩ := hdiv
    rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one h2,one_pow]
  apply congrArg (fun z : ZMod l => z^6)
  unfold y
  rw [mul_pow,←pow_mul,←mul_assoc,←pow_add,
    show c+(M-1)*(a/6*d)+a/6*d=c+M*(a/6*d) by
      rw [add_assoc, ←Nat.succ_mul,show (M-1).succ=M by omega],
    pow_add,pow_mul,hM,one_pow,mul_one]

theorem applyCheck83 {p q a c d t r M : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hm : 0<M) (hdM : 36∣M) (h8 : 8∣M) (hs : Check83 M) :
    (t-3)%8=6 := by
  have H := normalized83 h hm hdM
  obtain ⟨hp,hq,h5,h11,ha,hc,hb,hb0,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,hod,hot,hcop,_,hao,h3a,_,_,_,_,h3d,_⟩ := algebraic_reduction hp hq h5 h11 ha hc hb hb0
    (by omega) hr (by omega) hu ho hx hy
  have hd3 : ¬3∣d := fun he => by have := h3d he; omega
  have ht3 : ¬3 ∣ t := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp hcop.symm
  have ha1 := Nat.odd_iff.mp hao
  have hd1 := Nat.odd_iff.mp hod
  have ht1 := Nat.odd_iff.mp hot
  rw [← Nat.mod_mod_of_dvd (t-3) h8]
  exact hs _ _ _ _ (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ hm)
    (by rw [Nat.mod_mod_of_dvd d (show 2∣M/6 by omega)]; omega)
    (by rw [Nat.mod_mod_of_dvd d (show 3∣M/6 by omega)]; omega)
    (by rw [Nat.mod_mod_of_dvd (t-3) (show 2∣M by omega)]; omega)
    (by rw [Nat.mod_mod_of_dvd (t-3) (show 3∣M by omega)]; omega) H

end Stage83

#print axioms Stage83.reduceField83
#print axioms Stage83.reduceLocal83
#print axioms Stage83.normalized83
#print axioms Stage83.applyCheck83
