import Direction100

/-! The orientation with a large power of two on the right. -/
namespace Stage101
open Stage100
set_option maxHeartbeats 1500000

private theorem largeRight101 {A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (oA : Odd A) (h4 : B%4=1)
    (ha : 3≤a) (hc : 0<c) (hd : 2≤d) (hdA : d<A)
    (ht : 2^v<A) (hBC : B^c≤2^u)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) :
    c=1 ∧ A^2<B ∧ ∃ s e T : ℕ, B-1=2^s*T ∧ u=s+e ∧ T<2^e ∧ 2^e≤d ∧ 0<T := by
  obtain ⟨hl,_,hu⟩ := smallBase100 oA hB h4 hd hf
  have hh : A^2<B^c := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    have h3 := Nat.pow_le_pow_right (by omega : 0<A) ha
    rw [show (3:ℕ)=2+1 by decide,pow_succ'] at h3
    have := Nat.mul_le_mul_right (B^c) ht.le
    omega
  have hAB : A<B := by
    by_contra! h
    have hm := Nat.mul_le_mul hdA.le (by omega : B-1≤A)
    rw [←pow_two] at hm
    omega
  have hc1 : c=1 := by
    by_contra hn
    have hm := (Nat.mul_lt_mul_of_pos_left (by omega : B-1<B) (by omega : 0<d)).trans_le
      (Nat.mul_le_mul_right B (by omega : d≤B))
    rw [←pow_two] at hm
    have := Nat.pow_le_pow_right (by omega : 0<B) (by omega : 2≤c)
    omega
  rw [hc1,pow_one] at hh hBC
  let s := (B-1).factorization 2
  let e := d.factorization 2
  let T := (B-1)/2^s
  have hT : B-1=2^s*T := (Nat.ordProj_mul_ordCompl_eq_self (B-1) 2).symm
  have he' : 2^e≤d := Nat.ordProj_le 2 (by omega)
  have ht' : T<2^e := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^s)
    rw [←hT,←pow_add,←show u=s+e from hu]
    omega
  exact ⟨hc1,hh,s,e,T,hT,hu,ht',he',Nat.ordCompl_pos 2 (by omega)⟩

private theorem signAvoid101 {x y m q : ℕ} (h : x≠y) (hx : 0<x) (hxy : x+y<m)
    (hs : (x:ℤ)*(-1)^q ≡ (y:ℤ) [ZMOD (m:ℤ)]) : False := by
  rcases Nat.even_or_odd q with hp|hp
  · rw [hp.neg_one_pow,mul_one] at hs
    have hu := Int.natCast_modEq_iff.mp hs
    change x%m=y%m at hu
    rw [Nat.mod_eq_of_lt (by omega : x<m),Nat.mod_eq_of_lt (by omega : y<m)] at hu
    exact h hu
  rw [hp.neg_one_pow,mul_neg_one] at hs
  have hz : m∣y+x := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.modEq_zero_iff_dvd.mp
    push_cast
    simpa only [neg_add_cancel] using hs.symm.add_right ((x:ℤ))
  have := Nat.le_of_dvd (by omega : 0<y+x) hz
  omega

/-- Two distinct small positive coefficients cannot be related by a power
of `A` modulo a large divisor of `A^a+1`. -/
theorem smallInverse101 {A B a b T X : ℕ} (hA : 1<A) (ha : 3≤a)
    (hgap : A^(a-1)+A<B) (ht : 0<T) (htx : T<X) (hx : X<A)
    (he : (A:ℤ)^a ≡ -1 [ZMOD (B:ℤ)])
    (hf : (X:ℤ)*A^b ≡ (T:ℤ) [ZMOD (B:ℤ)]) : False := by
  obtain ⟨k,hk,q,hq⟩ : ∃ k<a, ∃ q, b+k=a*q := by
    have hr := Nat.mod_lt b (by omega : 0<a)
    have heq := Nat.div_add_mod b a
    by_cases hz : b%a=0
    · exact ⟨0,by omega,b/a,by omega⟩
    · exact ⟨a-b%a,by omega,b/a+1,by rw [mul_add,mul_one]; omega⟩
  have hm := hf.mul_right ((A:ℤ)^k)
  rw [mul_assoc,←pow_add,hq,pow_mul] at hm
  have hr := ((he.pow q).mul_left ((X:ℤ))).symm.trans hm
  have hA0 : 0<A := by omega
  by_cases hk' : k=a-1
  · have hh := hr.mul_right ((A:ℤ))
    rw [mul_right_comm,mul_assoc (T:ℤ),←pow_succ,show k+1=a by omega] at hh
    have hz := hh.trans (he.mul_left (T:ℤ))
    rw [mul_neg_one] at hz
    have hg : X*A+T<B := by
      have hl := Nat.mul_le_mul_right A hx.le
      rw [←pow_two] at hl
      have := Nat.pow_le_pow_right hA0 (show 2≤a-1 by omega)
      omega
    have hne : X*A ≠ T := by have := Nat.le_mul_of_pos_right X hA0; omega
    apply signAvoid101 (q:=q+1) hne (Nat.mul_pos (ht.trans htx) hA0) hg
    push_cast
    rw [pow_succ,←mul_assoc,mul_neg_one]
    simpa only [neg_neg] using hz.neg
  have hg : X+T*A^k<B := by
    have hl := Nat.mul_le_mul_right (A^k) (show T≤A by omega)
    rw [←pow_succ'] at hl
    have := Nat.pow_le_pow_right hA0 (by omega : k+1≤a-1)
    omega
  have hne : X≠T*A^k := by
    by_cases h : k=0
    · rw [h,pow_zero,mul_one]; omega
    have := Nat.le_self_pow h A
    have := Nat.le_mul_of_pos_left (A^k) ht
    omega
  apply signAvoid101 (q:=q) hne (by omega) hg
  push_cast
  exact hr

/-- If the power of two on the right is at least `B^c`, there is no solution.
This does not require parity assumptions on the exponents. -/
theorem centerNoFermat101 {A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (oA : Odd A) (h4 : B%4=1)
    (ha : 3≤a) (hc : 0<c) (hd : 2≤d) (hdA : d<A)
    (ht : 2^v<A) (hBC : B^c≤2^u)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) : False := by
  obtain ⟨hc1,_,s,e,T,hT,hu,ht',he',hT0⟩ :=
    largeRight101 hA hB oA h4 ha hc hd hdA ht hBC he hf
  rw [hc1,pow_one] at he
  have hgap : A^(a-1)+A<B := by
    have hm := Nat.pow_le_pow_right (by omega : 0<A) (show 2≤a-1 by omega)
    have hl := Nat.mul_le_mul_right (A^(a-1)) (show 2^v+1≤A by omega)
    rw [add_mul,one_mul,←pow_succ',Nat.sub_add_cancel (by omega)] at hl
    apply Nat.lt_of_mul_lt_mul_left (a:=2^v)
    rw [mul_add,←he]
    nlinarith only [hm,hl,Nat.mul_le_mul_right A ht.le]
  apply smallInverse101 (b:=b) hA ha hgap hT0 ht' (he'.trans_lt hdA)
  · apply Int.ModEq.add_right_cancel' 1
    rw [neg_add_cancel]
    apply Int.modEq_zero_iff_dvd.mpr
    exact_mod_cast (show B∣A^a+1 by rw [he]; exact dvd_mul_left _ _)
  have heq : B*(2^e*A^b)=(2^u*A^b)*T+2^e*A^b := by
    conv_lhs => lhs; rw [←Nat.sub_add_cancel hB.le,hT]
    rw [hu,pow_add]
    ring
  have hmod : 2^e*A^b ≡ T [MOD B] := by
    apply Nat.ModEq.add_left_cancel' (2^u*A^b*T)
    rw [←heq,←add_one_mul,←hf]
    exact (dvd_mul_right B _).modEq_zero_nat.trans
      (dvd_mul_of_dvd_left (dvd_pow_self B (show d≠0 by omega)) T).zero_modEq_nat
  exact_mod_cast Int.natCast_modEq_iff.mpr hmod

end Stage101
