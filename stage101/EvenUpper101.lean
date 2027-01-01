import Opposite100

/-! A cofactor obstruction for the orientation b < a. -/
namespace Stage101
open Stage100
set_option maxHeartbeats 1500000

theorem inverted101 {A B a b c d u v : ℕ}
    (hB : 1<B) (oB : Odd B) (hba : b≤a) (hd : 2≤d)
    (hv : 0<v) (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (ht : 2^v<A^b) :
    ∃ k t : ℕ, k<d ∧ 0<t ∧ B^k=A^b*t+2^v ∧ t*B<2^u := by
  let k := d-c%d
  have hk : k<d := by
    have hh := Nat.mod_lt c (show 0<d by omega)
    have hne : c%d ≠ 0 := by
      intro hz
      have hh' := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero hz)
      rw [hcd.gcd_eq_one] at hh'
      omega
    unfold k
    omega
  have hm : d∣c+k := by
    have hh := Nat.mod_lt c (show 0<d by omega)
    have := Nat.mod_add_div c d
    refine ⟨c/d+1,?_⟩
    rw [mul_add,mul_one]
    unfold k
    omega
  have hb : B^(c+k) ≡ 1 [MOD A^b] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0<B))).mpr
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one B hm)
    rw [hf,Nat.add_sub_cancel]
    exact dvd_mul_left _ _
  have hx : 2^v*B^c ≡ 1 [MOD A^b] := by
    rw [←he]
    exact ((Nat.modEq_iff_dvd' (by omega : 1≤A^a+1)).mpr
      (by rw [Nat.add_sub_cancel]; exact pow_dvd_pow _ hba)).symm
  have hh : B^k ≡ 2^v [MOD A^b] := by
    have hh := (hx.mul_right (B^k)).symm
    rw [one_mul,mul_assoc,←pow_add] at hh
    simpa using hh.trans (hb.mul_left (2^v))
  have hl : A^b≤B^k := by
    by_contra! h
    have heq := hh.eq_of_lt_of_lt h ht
    have := Nat.odd_iff.mp (oB.pow (n:=k))
    have := dvd_pow_self 2 hv.ne'
    omega
  obtain ⟨t,ht'⟩ := (Nat.modEq_iff_dvd' (ht.le.trans hl)).mp hh.symm
  have hp : 0<t := by
    by_contra! hn
    rw [show t=0 by omega,mul_zero] at ht'
    omega
  have heq : B^k=A^b*t+2^v := by omega
  refine ⟨k,t,hk,hp,heq,?_⟩
  have hs := Nat.pow_le_pow_right (by omega : 0<B) hk
  rw [pow_succ,heq,hf,add_mul,mul_assoc,mul_comm (2^u)] at hs
  have := Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide : 0<2) (n:=v))
  exact Nat.lt_of_mul_lt_mul_left (a:=A^b) (by omega)

/-- The odd factor (B+1)/2 of B²−1 divides both A^b and 2^v+1. -/
theorem bridge101 {A B a b c d u v : ℕ}
    (hB : 1<B) (hB4 : B%4=1) (hba : b≤a) (oc : Odd c) (ed : Even d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) :
    B-1 ≤ 2^(v+1) := by
  let U := (B+1)/2
  have ou : Odd U := Nat.odd_iff.mpr (by unfold U; omega)
  have hU : U ∣ B+1 := ⟨2, by unfold U; omega⟩
  have hd : U ∣ B^d-1 := by
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one B (even_iff_two_dvd.mp ed))
    rw [show B^2-1=(B+1)*(B-1) by
      rw [Nat.mul_sub,mul_one,add_mul,one_mul,pow_two]; omega]
    exact dvd_mul_of_dvd_left hU _
  rw [hf,Nat.add_sub_cancel] at hd
  have hu : U ∣ A^b :=
    ((Nat.coprime_two_right.mpr ou).pow_right u).dvd_of_dvd_mul_left hd
  have ha := hu.trans (pow_dvd_pow A hba)
  have hh : U ∣ B^c+1 := hU.trans (by simpa using oc.nat_add_dvd_pow_add_pow B 1)
  have hw := Nat.dvd_sub (dvd_mul_of_dvd_right hh (2^v)) ha
  rw [mul_add,mul_one,←he,show A^a+1+2^v-A^a=2^v+1 by rw [add_assoc,Nat.add_sub_cancel_left,add_comm]] at hw
  have := Nat.le_of_dvd (by positivity : 0<(2:ℕ)^v+1) hw
  rw [pow_succ]
  unfold U at this
  omega

/-- The inverse power produces a positive cofactor t with
2^(s−1) ∣ t+1 and t < 2^e, where s = ν₂(B−1), e = ν₂(d). -/
theorem upperEven101 {A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (hA4 : A%4=3) (hB4 : B%4=1)
    (oa : Odd a) (ob : Odd b) (hba : b≤a) (oc : Odd c)
    (hd : 2≤d) (ed : Even d) (hv : 0<v) (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) (ht : 2^v<A) :
    2^u≤2*d^2 := by
  have oA := Nat.odd_iff.mpr (by omega : A%2=1)
  have oB := Nat.odd_iff.mpr (by omega : B%2=1)
  have ht' : 2^v<A^b := ht.trans_le (Nat.le_self_pow ob.pos.ne' A)
  obtain ⟨k,t,_,_,heq,hlt⟩ := inverted101 hB oB hba hd hv hcd he hf ht'
  let s := (B-1).factorization 2
  let e := d.factorization 2
  have hus : u=s+e := (smallBase100 oA hB hB4 hd hf).2.2
  have hs : 2^s ∣ B-1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hBs := Nat.le_of_dvd (by omega : 0<B-1) hs
  have hsv : s-1≤v := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (hBs.trans (bridge101 hB hB4 hba oc ed he hf))
    omega
  have hAv : 2^v ∣ A+1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (valPlus100 hA hA4 oB oa he).ge
  have hA' : 2^(s-1) ∣ A^b+1 :=
    ((pow_dvd_pow 2 hsv).trans hAv).trans (by simpa using ob.nat_add_dvd_pow_add_pow A 1)
  have hB' : 2^(s-1) ∣ B^k-1 :=
    ((pow_dvd_pow 2 (show s-1≤s by omega)).trans hs).trans
      (by simpa using Nat.pow_sub_one_dvd_pow_sub_one B (one_dvd k))
  have htt := Nat.dvd_sub
    (Nat.dvd_add (dvd_mul_of_dvd_left hA' t) (pow_dvd_pow 2 hsv)) hB'
  have hBk : 0<B^k := by positivity
  rw [add_mul,one_mul,show A^b*t+t+2^v-(B^k-1)=t+1 by omega] at htt
  have ht1 := Nat.le_of_dvd (by omega : 0<t+1) htt
  have ht2 : t<2^e := by
    rw [hus,pow_add] at hlt
    exact Nat.lt_of_mul_lt_mul_left (a:=2^s)
      (by rw [mul_comm (2^s) t]; exact (Nat.mul_le_mul_left t (by omega : 2^s≤B)).trans_lt hlt)
  have hse := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (ht1.trans (show t+1≤2^e by omega))
  have hde : 2^e ∣ d :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hed := Nat.le_of_dvd (by omega : 0<d) hde
  calc
    _ ≤ 2^(1+e*2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2*(2^e)^2 := by rw [pow_add,pow_one,pow_mul]
    _ ≤ 2*d^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hed _)

end Stage101
