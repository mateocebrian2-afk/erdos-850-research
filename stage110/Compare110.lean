import Away110

/-! If 3 is absent from X or from K, the fixed part is larger than the growing part. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2300000

private theorem cmp110 {s D W F B : ℕ} (hw : 1<W) (_hf : 1<F) (hfw : F≤W)
    (hs : s=1 ∨ s=2) (hd : 0<D) (hdw : D<W^2) (hb : W^4∣B)
    (he : s*B+D*W^2=(D*W^2+s)*(W*F)^2) :
    s*F^2=D ∨ s*F^2=D+W^2 := by
  obtain ⟨b,hb⟩ := hb
  rw [hb] at he
  have heq : s*F^2+W^2*(D*F^2)=D+W^2*(s*b) := by
    apply Nat.mul_left_cancel (show 0<W^2 by positivity)
    linarith only [he]
  have h : s*F^2 ≡ D [MOD W^2] := by
    have hh := (dvd_mul_right (W^2) (D*F^2)).modEq_zero_nat.add_left (s*F^2)
    have hh' := (dvd_mul_right (W^2) (s*b)).modEq_zero_nat.add_left D
    rw [add_zero,heq] at hh
    rw [add_zero] at hh'
    exact hh.symm.trans hh'
  have hu := Nat.pow_le_pow_left hfw 2
  have hu' : s*F^2≤2*W^2 := Nat.mul_le_mul (by omega) hu
  by_cases hlt : s*F^2<W^2
  · exact Or.inl (h.eq_of_lt_of_lt hlt hdw)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (show D≤s*F^2 by omega)).mp h.symm
  have hk1 : k=1 := by
    have hpos : 0<W^2 := by positivity
    rcases (show k=0 ∨ k=1 ∨ 2≤k by omega) with h|h|h
    · rw [h,mul_zero] at hk;omega
    · exact h
    linarith only [Nat.mul_le_mul_left (W^2) h,hk,hu',hd,show s*F^2-D+D=s*F^2 by omega]
  rw [hk1,mul_one] at hk
  omega

private theorem sq3 {z : ℕ} (hz : ¬3∣z) : z^2%3=1 := by
  rw [pow_two,Nat.mul_mod]
  rcases (show z%3=1 ∨ z%3=2 by omega) with h|h <;> rw [h]

theorem compare110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) (h3 : ¬3∣x+1 ∨ ¬3∣K) :
    ((x+1).gcd (K^(x+1)))^2<x+1 := by
  let X := x+1
  let W := X.gcd (K^X)
  let F := X/W
  let D := 3^(K.factorization 3)
  obtain ⟨hw,hk,hb⟩ := away110 hx hxy hs hd ht hred hn h3
  change 1<W at hw
  change K=D*W^2 at hk
  have hD : 0<D := by unfold D;positivity
  have hk0 : 0<K := by rw [hk];positivity
  obtain ⟨_,_,hprod,hsW,_⟩ := supportThree110 (show 0<X by unfold X;omega) hk0
  change W*F=X at hprod
  have hf : 1<F := by
    obtain ⟨p,hp,hpx,hpk,_⟩ := fixed109 hx hxy hs hd ht hred hn
    have hpf : p∣F := (hp.dvd_mul.mp (show p∣W*F by rw [hprod];exact hpx)).resolve_left
      (fun h => hpk (hsW p hp h))
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (a:=W) (by rw [hprod];unfold X;omega)) hpf)
  change W^2<X
  by_contra! hle
  have hfw : F≤W := Nat.le_of_mul_le_mul_left (by rw [hprod,←pow_two];exact hle) (by omega)
  have hdw : D<W^2 := by
    by_contra! hD'
    have h9 : 9∣K := by
      have hh : 4≤D := (Nat.pow_le_pow_left (show 2≤W by omega) 2).trans hD'
      have h2 : 2≤K.factorization 3 := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0<3) (show K.factorization 3≤1 by omega)
        unfold D at hh;omega
      rw [hk]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 h2) _
    have htH := fullStrip108 hx hxy hs hd ht hred (by omega) h9 hn
    have htk : K<t+1 := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
    have hKX := Nat.mul_le_mul (hle.trans hD') hle
    change X*X≤D*W^2 at hKX
    rw [←hk] at hKX
    unfold X at hKX
    linarith only [hKX,htk,Nat.le_of_dvd (by positivity) htH]
  obtain ⟨B,hB,hy,he,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  rw [hy,Nat.mul_div_cancel_left _ (by omega : 0<x+1)] at hb
  obtain ⟨s,hpar,heq⟩ : ∃ s : ℕ, ((s=1 ∧ 2∣t) ∨ (s=2 ∧ ¬2∣t)) ∧ s*B+K=(K+s)*X^2 := by
    unfold X
    rcases hred with ⟨h,h'⟩|⟨ho,h,h'⟩
    · rw [h,h'] at he
      exact ⟨1,Or.inl ⟨rfl,by omega⟩,by linarith only [he]⟩
    rw [h,h'] at he
    exact ⟨2,Or.inr ⟨rfl,ho⟩,by omega⟩
  rw [hk,←hprod] at heq
  have hh := cmp110 hw hf hfw (by omega : s=1 ∨ s=2) hD hdw hb heq
  by_cases hk3 : 3∣K
  · have hx3 : ¬3∣W*F := by rw [hprod];exact h3.resolve_right (by omega)
    have hw3 := sq3 (show ¬3∣W from fun h => hx3 (dvd_mul_of_dvd_left h _))
    have hf3 := sq3 (show ¬3∣F from fun h => hx3 (dvd_mul_of_dvd_right h _))
    have hD3 : 3∣D := dvd_pow_self 3
      (Nat.prime_three.factorization_pos_of_dvd hk0.ne' hk3).ne'
    have hsq := Nat.pow_le_pow_left hfw 2
    rcases hpar with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have hD1 : D=1 := by unfold D;rw [Nat.factorization_eq_zero_of_not_dvd hk3,pow_zero]
  have hk' : K=W^2 := by rwa [hD1,one_mul] at hk
  rcases hpar with ⟨rfl,_⟩|⟨rfl,ho⟩
  · have := Nat.pow_le_pow_left hfw 2
    have := Nat.one_lt_pow (by decide : 2≠0) hf
    omega
  have htJ : t=J ∧ t=K+2 := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  rw [←htJ.1] at hn
  obtain ⟨h48,_,_,hp⟩ := exceptionalOdd108 hx hxy hs hd ht htJ.2 ho (Or.inl ⟨hk3,hn⟩)
  have hkw := Nat.one_lt_pow (by decide : 2≠0) hw
  have hlt := (hp 2 (by norm_num;omega)).2.1
  rw [←hk'] at hle
  exact (not_lt_of_ge (Nat.pow_le_pow_left hle 2)) hlt
end Stage110
