import DetNormal99

/-! When five misses the common gap, the two extra powers of two in
the exceptional normal form have opposite, fixed parities. -/
namespace Stage99
open Stage98 Stage97 Stage96
set_option maxHeartbeats 1500000

private theorem sqFive (z : ℕ) : z^2%5=0 ∨ z^2%5=1 ∨ z^2%5=4 := by
  rw [pow_two,Nat.mul_mod]
  have h : z%5≤4 := by omega
  interval_cases hz : z%5 <;> decide

private theorem powTwoFive {k : ℕ} (h : k%2=0) :
    2^k%5=1 ∨ 2^k%5=4 := by
  have hh : 2^k=(2^(k/2))^2 := by rw [←pow_mul,show k/2*2=k by omega]
  have hd : ¬5∣2^k := fun h =>
    (by decide : ¬5∣2) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h)
  have he := sqFive (2^(k/2))
  rw [←hh] at he
  omega

private theorem squareThree (z : ℕ) : z^2%3=0 ∨ z^2%3=1 := by
  rw [pow_two,Nat.mul_mod]
  have h : z%3≤2 := by omega
  interval_cases hz : z%3 <;> decide

private theorem oddThree {z a : ℕ} (ha : a%2=1) : z^a%3=z%3 := by
  have h : z^3 ≡ z [MOD 3] := by
    change z^3%3=z%3
    rw [pow_succ,pow_two,Nat.mul_mod,Nat.mul_mod z z]
    have hh : z%3≤2 := by omega
    interval_cases hz : z%3 <;> decide
  have aux (k : ℕ) : z^(2*k+1) ≡ z [MOD 3] := by
    induction k with
    | zero => simp; exact Nat.ModEq.refl _
    | succ k ih =>
      rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
      exact (ih.mul_right _).trans (by simpa only [show z*z^2=z^3 by ring] using h)
  have hh := aux (a/2)
  rw [show 2*(a/2)+1=a by omega] at hh
  exact hh

private theorem evenD {A B a b c d u v : ℕ}
    (ha : 0<a) (hb : 0<b) (ex : A^a+1=2^v*B^c) (ey : B^d=2^u*A^b+1)
    (hA : 3∣A) (hv : v%2=1) : d%2=0 ∧ c%2=1 := by
  have h0 := dvd_pow hA ha.ne'
  have h1 := dvd_mul_of_dvd_right (dvd_pow hA hb.ne') (2^u)
  have h := congrArg (· % 3) ex
  dsimp only at h
  rw [Nat.mul_mod,oddThree hv] at h
  have hc : c%2=1 := by
    have hh := squareThree (B^(c/2))
    by_contra hn
    rw [←pow_mul,show c/2*2=c by omega] at hh
    omega
  refine ⟨?_,hc⟩
  by_contra hn
  have := oddThree (z:=B) (by omega : d%2=1)
  have := oddThree (z:=B) hc
  omega

private theorem squareEnd {X Y B c d v : ℕ} (h : (X%5=1 ∧ Y%5=2) ∨ (X%5=2 ∧ Y%5=1))
    (ex : X+2=2^(v+1)*B^c) (ey : Y+2=2*B^d)
    (hd : d%2=0) (hc : c%2=1) (hv : v%2=1) : False := by
  have hh := sqFive (B^(d/2))
  rw [←pow_mul,show d/2*2=d by omega] at hh
  have h4 : B^d%5=4 := by omega
  have he := congrArg (· % 5) ex
  dsimp only at he
  rw [Nat.mul_mod] at he
  have hk : B^c%5=1 ∨ B^c%5=4 := by
    rcases powTwoFive (show (v+1)%2=0 by omega) with hh|hh <;> rw [hh] at he <;> omega
  have hs : (B^c)^2 ≡ 1 [MOD 5] := by
    change (B^c)^2%5=1%5
    rw [pow_two,Nat.mul_mod]
    rcases hk with h|h <;> rw [h]
  have h1 := hs.pow (d/2)
  rw [←pow_mul,←pow_mul,show 2*(d/2)=d by omega,one_pow,mul_comm c d] at h1
  have ht : (B^d)^2 ≡ 1 [MOD 5] := by
    change (B^d)^2%5=1%5
    rw [pow_two,Nat.mul_mod,h4]
  have h2 := (ht.pow (c/2)).mul_right (B^d)
  rw [←pow_mul,←pow_succ,show 2*(c/2)+1=c by omega,←pow_mul,one_pow,one_mul] at h2
  have : B^d%5=1%5 := h2.symm.trans h1
  omega

private theorem threeLeft {X Y : ℕ} (hx : 0<X) (hy : 0<Y)
    (hn : normal99 X Y) (h5 : X%5≠Y%5) : 3∣X := by
  have aux {x y : ℕ} (hx : 0<x) (hxy : x<y)
      (hs : normal99 x y ∨ normal99 y x) (h5 : x%5≠y%5) : 3∣x ∧ 3∣y := by
    obtain ⟨hs,hr⟩ := (normalIff99 hx hxy).mpr hs
    rcases rankDichotomy99 hx hxy hs hr with ⟨_,h⟩|⟨_,h,_⟩
    · omega
    exact ⟨h,(hs 0 (by decide) 3 Nat.prime_three).mp h⟩
  rcases lt_or_gt_of_ne (by omega : X≠Y) with h|h
  · exact (aux hx h (.inl hn) h5).1
  exact (aux hy h (.inr hn) (Ne.symm h5)).2

theorem normalFive99 {X Y A B a b c d u v : ℕ} (hA : 1<A) (hB : 1<B)
    (ho : Odd A) (ho' : Odd B) (hcop : Nat.Coprime A B)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (hu : 0<u) (hv : 0<v)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (ex : X=2*A^a) (ey : Y=2^(u+1)*A^b) (ex2 : X+2=2^(v+1)*B^c) (ey2 : Y+2=2*B^d)
    (he : same98 (X+1) (Y+1)) (h5 : X%5≠Y%5) :
    3∣A ∧ u%2=1 ∧ v%2=0 ∧ B%3=1 := by
  have hn : normal99 X Y := ⟨A,B,a,b,c,d,u,v,hA,hB,ho,ho',hcop,ha,hb,hc,hd,hu,hv,hab,hcd,
    ex,ey,ex2,ey2,he⟩
  have hx : 0<X := by rw [ex]; positivity
  have hy : 0<Y := by rw [ey]; positivity
  have h3 := threeLeft hx hy hn h5
  rw [ex] at h3
  have harr := Nat.prime_three.dvd_of_dvd_pow
    ((Nat.prime_three.dvd_mul.mp h3).resolve_left (by decide))
  have hs := (normalSupport99 hn).1
  have hmod : (X%5=1 ∧ Y%5=2) ∨ (X%5=2 ∧ Y%5=1) := by
    have hf0 := hs 0 (by decide) 5 (by decide)
    have hf1 := hs 1 (by decide) 5 (by decide)
    have hf2 := hs 2 (by decide) 5 (by decide)
    clear * - hf0 hf1 hf2 h5
    simp only [Nat.add_zero] at hf0
    omega
  obtain ⟨_,ha',hb',_,_,_⟩ := normalSigns99 ho ho' hu hcd ex ey ex2 ey2 hs
  have hua : u%2=1 := by
    by_contra hh
    have := Nat.odd_iff.mp ha'
    have := Nat.odd_iff.mp hb'
    have hp : (2^((u+2)/2)*A^((a+b)/2))^2 = X*Y := by
      rw [mul_pow,←pow_mul,←pow_mul,show (u+2)/2*2=u+2 by omega,
        show (a+b)/2*2=a+b by omega,ex,ey,pow_succ' 2 (u+1),pow_add]
      ring
    have hz := sqFive (2^((u+2)/2)*A^((a+b)/2))
    rw [hp,Nat.mul_mod] at hz
    rcases hmod with ⟨hl,hr⟩|⟨hl,hr⟩ <;> rw [hl,hr] at hz <;> omega
  obtain ⟨h0,h1⟩ := normalEquations99 ex ey ex2 ey2
  have hve : v%2=0 := by
    by_contra hh
    have ht : v%2=1 := by omega
    obtain ⟨he,hf⟩ := evenD ha hb h0 h1 harr ht
    exact squareEnd hmod ex2 ey2 he hf ht
  refine ⟨harr,hua,hve,?_⟩
  have hda := dvd_pow harr ha.ne'
  have hdb := dvd_mul_of_dvd_right (dvd_pow harr hb.ne') (2^u)
  by_cases hh : d%2=1
  · have := oddThree (z:=B) hh
    omega
  have hce : c%2=1 := by
    by_contra hc'
    have := Nat.eq_one_of_dvd_coprimes hcd (show 2∣c by omega) (by omega)
    omega
  have h2 := squareThree (2^(v/2))
  rw [←pow_mul,show v/2*2=v by omega] at h2
  have hh := congrArg (· % 3) h0
  dsimp only at hh
  rw [Nat.mul_mod,oddThree hce] at hh
  rcases h2 with h|h <;> rw [h] at hh <;> omega

end Stage99
