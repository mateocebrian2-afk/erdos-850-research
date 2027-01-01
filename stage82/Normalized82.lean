import Main79

namespace Stage82
open Cubic850
set_option maxHeartbeats 2800000

/-- A necessary field condition for each auxiliary prime.
    The variables D and R are reduced modulo M/6, and U modulo M. -/
def Local82 (M A D R U : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → 5≤l → l≤500000 → l-1 ∣ M →
    ∃ y : ZMod l, y≠0 ∧ 1+2^A*y^6 ≠ 0 ∧
      (3^U*(1+2^A*y^6)^3-1)^6 = 2^(6*R)*y^(6*D)

/-- A finite screening statement, with the conclusion supplied separately. -/
def Check82 (M : ℕ) (result : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ A D R U : ℕ, (A=1 ∨ A=5) → D<M/6 → R<M/6 → U<M →
    D%2=1 → D%3≠0 → U%2=0 → U%3≠0 → Local82 M A D R U → result A D R U

/-- Finite computation premise. The accompanying C++ verification of
    these statements is external to the Lean kernel. -/
def screen82 : Prop :=
  Check82 332640 (fun A _ R U => A=1 ∧ U%1680=1678 ∧ R%210=1 ∧ U%11≠0) ∧
  ∀ l : ℕ, l.Prime → 13≤l → l≤31 →
    Check82 (166320*l) (fun A _ _ U => A=1 → U%l≠0)

private theorem reducePow82 {l M : ℕ} [Fact l.Prime] {x : ZMod l}
    (hx : x≠0) (hl : l-1 ∣ M) (n : ℕ) : x^(n%M)=x^n := by
  obtain ⟨j,hj⟩ := hl
  have H : x^M=1 := by rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]
  calc
    x^(n%M) = x^(n%M+M*(n/M)) := by rw [pow_add,pow_mul,H,one_pow,mul_one]
    _ = x^n := by rw [Nat.mod_add_div]

private theorem reduceSix82 {l M : ℕ} [Fact l.Prime] {x : ZMod l}
    (hx : x≠0) (hl : l-1 ∣ M) (h6 : 6 ∣ M) (n : ℕ) :
    x^(6*(n%(M/6)))=x^(6*n) := by
  have h : 6*(n%(M/6)) = 6*n % M := by
    conv => rhs; rw [←Nat.mul_div_cancel' h6]
    rw [Nat.mul_mod_mul_left]
  rw [h,reducePow82 hx hl]

/-- Nonnegative choice of c - (a/6)d modulo M/6. -/
def residue82 (M a c d : ℕ) := (c+(M-1)*((a/6)*d))%(M/6)

theorem normalized82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) {M : ℕ} (hm : 0<M) (h6 : 6∣M) :
    Local82 M (a%6) (d%(M/6)) (residue82 M a c d) ((t-3)%M) := by
  obtain ⟨hp,hq,h5,h11,ha,hc,hb,hb0,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨hr1,_,_,_,_,_,_,_,hpq,_⟩ := algebraic_reduction hp hq h5 h11 ha hc hb hb0
    (by omega) hr (by omega) hu ho hx hy
  rw [hr1,pow_one,add_comm] at hx
  have hpp : p ≤ p^6 := by simpa using Nat.pow_le_pow_right hp.pos (show 1≤6 by decide)
  have hpq' : p < q := lt_of_le_of_lt hpp hpq
  intro l hl hl5 hlmax hdiv
  letI : Fact l.Prime := ⟨hl⟩
  have h2 : (2:ZMod l)≠0 := by
    exact_mod_cast (show (↑(2:ℕ):ZMod l) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3:ZMod l)≠0 := by
    exact_mod_cast (show (↑(3:ℕ):ZMod l) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hp' : (p:ZMod l)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hh => (hl.ne_one ((hp.eq_one_or_self_of_dvd l hh).resolve_right (by omega)))
  have hq' : (q:ZMod l)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hh => (hl.ne_one ((hq.eq_one_or_self_of_dvd l hh).resolve_right (by omega)))
  let y := (2:ZMod l)^(a/6)*p
  have hy0 : y≠0 := mul_ne_zero (pow_ne_zero _ h2) hp'
  have hx' : (1:ZMod l)+2^a*(p:ZMod l)^6=3*q := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) hx
  have hX : 1+2^(a%6)*y^6=3*q := by
    unfold y
    rw [mul_pow,←pow_mul,←mul_assoc,←pow_add,mul_comm (a/6),Nat.mod_add_div]
    exact hx'
  refine ⟨y,hy0,hX.trans_ne (mul_ne_zero h3 hq'),?_⟩
  have hY : (2:ZMod l)^c*p^d+1=3^t*(q:ZMod l)^3 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) hy
  rw [reducePow82 h3 hdiv,hX,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : 3≤t),
    ←hY,add_sub_cancel_right,residue82,reduceSix82 h2 hdiv h6,reduceSix82 hy0 hdiv h6,
    mul_comm 6 d,mul_comm 6 _,pow_mul,pow_mul,←mul_pow]
  have hM : (2:ZMod l)^M=1 := by
    obtain ⟨j,hj⟩ := hdiv
    rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one h2,one_pow]
  apply congrArg (fun z : ZMod l => z^6)
  unfold y
  rw [mul_pow,←pow_mul,←mul_assoc,←pow_add,
    show c+(M-1)*(a/6*d)+a/6*d=c+M*(a/6*d) by
      rw [add_assoc, ←Nat.succ_mul,show (M-1).succ=M by omega],
    pow_add,pow_mul,hM,one_pow,mul_one]

theorem applyCheck82 {p q a c d t r M : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p)
    {result : ℕ → ℕ → ℕ → ℕ → Prop} (hm : 0<M) (hdM : 36∣M)
    (hs : Check82 M result) :
    result (a%6) (d%(M/6)) (residue82 M a c d) ((t-3)%M) := by
  have H := normalized82 h hpmin hm (show 6∣M by omega)
  obtain ⟨hp,hq,h5,h11,ha,hc,hb,hb0,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,hod,hot,hcop,_,hao,h3a,_,_,_,_,h3d,_⟩ := algebraic_reduction hp hq h5 h11 ha hc hb hb0
    (by omega) hr (by omega) hu ho hx hy
  have hd3 : ¬3∣d := fun he => by have := h3d he; omega
  have ht3 : ¬3 ∣ t := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp hcop.symm
  have ha1 := Nat.odd_iff.mp hao
  have hd1 := Nat.odd_iff.mp hod
  have ht1 := Nat.odd_iff.mp hot
  exact hs _ _ _ _ (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ hm)
    (by rw [Nat.mod_mod_of_dvd d (show 2∣M/6 by omega)]; omega)
    (by rw [Nat.mod_mod_of_dvd d (show 3∣M/6 by omega)]; omega)
    (by rw [Nat.mod_mod_of_dvd (t-3) (show 2∣M by omega)]; omega)
    (by rw [Nat.mod_mod_of_dvd (t-3) (show 3∣M by omega)]; omega) H

theorem baseResidues82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hs : screen82) :
    a%6=1 ∧ (t-3)%1680=1678 ∧ residue82 332640 a c d % 210 = 1 ∧ (t-3)%11≠0 := by
  have H := applyCheck82 h hpmin (by decide) (by decide) hs.1
  rw [Nat.mod_mod_of_dvd (t-3) (show 1680∣332640 by decide),
      Nat.mod_mod_of_dvd (t-3) (show 11∣332640 by decide)] at H
  exact H

theorem periodFilter82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hs : screen82) :
    a%6=1 ∧ (t-3)%4=2 ∧ ∀ l : ℕ, l.Prime → 3≤l → l≤31 → ¬l∣t-3 := by
  obtain ⟨hA,hU,_,h11⟩ := baseResidues82 h hpmin hs
  refine ⟨hA,by omega,?_⟩
  intro l hl h3 h31
  by_cases h13 : 13≤l
  · have H := applyCheck82 h hpmin (by omega : 0<166320*l)
        (dvd_mul_of_dvd_left (by decide : 36∣166320) _) (hs.2 l hl h13 h31) hA
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left l 166320)] at H
    exact fun hh => H (Nat.mod_eq_zero_of_dvd hh)
  · have choices : l=3 ∨ l=5 ∨ l=7 ∨ l=11 := by
      interval_cases l <;> first | omega | norm_num at hl
    rcases choices with rfl|rfl|rfl|rfl <;> omega

end Stage82

#print axioms Stage82.normalized82
#print axioms Stage82.applyCheck82
#print axioms Stage82.baseResidues82
#print axioms Stage82.periodFilter82
