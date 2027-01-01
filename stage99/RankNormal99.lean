import RankBases99

/-! An exceptional match is equivalent to two odd-base equations with
one support test at the centers. The roles of X and Y are reversible. -/
namespace Stage99
open Stage98
set_option maxHeartbeats 1500000

def normal99 (X Y : ℕ) : Prop :=
  ∃ A B a b c d u v : ℕ, 1<A ∧ 1<B ∧ Odd A ∧ Odd B ∧ Nat.Coprime A B ∧
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<u ∧ 0<v ∧ Nat.Coprime a b ∧ Nat.Coprime c d ∧
    X=2*A^a ∧ Y=2^(u+1)*A^b ∧ X+2=2^(v+1)*B^c ∧ Y+2=2*B^d ∧
    same98 (X+1) (Y+1)

private theorem half {z : ℕ} (h : z%4=2) : z=2*oddPart99 z := by
  have hp (k : ℕ) := Nat.prime_two.pow_dvd_iff_le_factorization (k:=k) (n:=z) (by omega)
  have hl := (hp (k:=1)).mp (by norm_num; omega)
  have hh : ¬2≤z.factorization 2 := fun hh => (show ¬2^2∣z by norm_num; omega) ((hp (k:=2)).mpr hh)
  have he := oddFactor99 z
  rw [show z.factorization 2=1 by omega,pow_one] at he
  exact he.symm

private theorem high {z : ℕ} (hz : 0<z) (h : z%4=0) :
    ∃ u : ℕ, 0<u ∧ z=2^(u+1)*oddPart99 z := by
  have hh : 2≤z.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hz.ne').mp (by norm_num; omega)
  refine ⟨z.factorization 2-1,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega),oddFactor99]

private theorem oriented {X Y : ℕ} (_hx : 0<X) (hy : 0<Y)
    (hs : same98 (X+1) (Y+1)) (hX : X%4=2) (hY : Y%4=0)
    (h0 : oddPowers99 X Y) (h2 : oddPowers99 (X+2) (Y+2)) : normal99 X Y := by
  obtain ⟨A,a,b,hA,hA2,ha,hb,hab,he,hf⟩ := h0
  obtain ⟨B,c,d,hB,hB2,hc,hd,hcd,hg,hh⟩ := h2
  obtain ⟨u,hu,hu'⟩ := high hy hY
  obtain ⟨v,hv,hv'⟩ := high (by omega : 0<X+2) (by omega)
  have ex := half hX
  have ey := half (by omega : (Y+2)%4=2)
  rw [he] at ex
  rw [hf] at hu'
  rw [hg] at hv'
  rw [hh] at ey
  refine ⟨A,B,a,b,c,d,u,v,hA,hB,Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),?_,
    ha,hb,hc,hd,hu,hv,hab,hcd,ex,hu',hv',ey,hs⟩
  apply Nat.coprime_of_dvd
  intro p hp hA' hB'
  have hpx : p∣X := by rw [ex]; exact dvd_mul_of_dvd_right (dvd_pow hA' ha.ne') _
  have hpx2 : p∣X+2 := by rw [hv']; exact dvd_mul_of_dvd_right (dvd_pow hB' hc.ne') _
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((Nat.dvd_add_right hpx).mp hpx2)
  subst p
  exact hA2 hA'

theorem rankNormal99 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : relation99 x y) :
    normal99 x y ∨ normal99 y x := by
  obtain ⟨h0,h2⟩ := (rankBases99 hx hxy hs).mp hr
  rcases rankResidues99 hx hxy hs hr with ⟨h1,h3⟩|⟨h1,h3⟩
  · exact Or.inr (oriented (hx.trans hxy) hx (fun p hp => (hs 1 (by decide) p hp).symm)
      h3 h1 (swapPowers99 h0) (swapPowers99 h2))
  exact Or.inl (oriented hx (hx.trans hxy) (hs 1 (by decide)) h1 h3 h0 h2)

theorem normalEquations99 {X Y A B a b c d u v : ℕ}
    (ex : X=2*A^a) (ey : Y=2^(u+1)*A^b) (ex2 : X+2=2^(v+1)*B^c) (ey2 : Y+2=2*B^d) :
    A^a+1=2^v*B^c ∧ B^d=2^u*A^b+1 := by
  rw [pow_succ',mul_assoc] at ey ex2
  omega

theorem stripPowers99 {A : ℕ} (hA : Odd A) (s a : ℕ) : oddPart99 (2^s*A^a)=A^a := by
  have gz : A.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd
    (by have := Nat.odd_iff.mp hA; omega)
  rw [oddMul99,oddPow99,oddPow99,show oddPart99 2=1 by
    unfold oddPart99; rw [Nat.prime_two.factorization_self]; decide,
    show oddPart99 A=A by simp [oddPart99,gz],one_pow,one_mul]

private theorem pair {A a b s t : ℕ} (hA : 1<A) (h2 : Odd A) (ha : 0<a) (hb : 0<b)
    (hs : 0<s) (ht : 0<t) (hc : Nat.Coprime a b) :
    same98 (2^s*A^a) (2^t*A^b) ∧ oddPowers99 (2^s*A^a) (2^t*A^b) := by
  refine ⟨?_,A,a,b,hA,by have := Nat.odd_iff.mp h2; omega,ha,hb,hc,stripPowers99 h2 s a,stripPowers99 h2 t b⟩
  intro p hp
  have eq (k l : ℕ) (hk : 0<k) (hl : 0<l) : p∣2^k*A^l ↔ p∣2 ∨ p∣A := by
    rw [hp.dvd_mul]
    exact or_congr ⟨hp.dvd_of_dvd_pow,fun h => dvd_pow h hk.ne'⟩
      ⟨hp.dvd_of_dvd_pow,fun h => dvd_pow h hl.ne'⟩
  exact (eq s a hs ha).trans (eq t b ht hb).symm

theorem normalSupport99 {X Y : ℕ} (hn : normal99 X Y) :
    (∀ i : ℕ, i≤2 → same98 (X+i) (Y+i)) ∧ oddPowers99 X Y ∧ oddPowers99 (X+2) (Y+2) := by
  obtain ⟨A,B,a,b,c,d,u,v,hA,hB,hA2,hB2,_,ha,hb,hc,hd,_,_,hab,hcd,ex,ey,ex2,ey2,hs⟩ := hn
  have h0 := pair hA hA2 ha hb (by decide : 0<1) (Nat.succ_pos u) hab
  have h2 := pair hB hB2 hc hd (Nat.succ_pos v) (by decide : 0<1) hcd
  rw [pow_one,←ex,←ey] at h0
  rw [pow_one,←ex2,←ey2] at h2
  refine ⟨?_,h0.2,h2.2⟩
  intro i hi
  interval_cases i
  · exact h0.1
  · exact hs
  exact h2.1

theorem normalIff99 {x y : ℕ} (hx : 0<x) (hxy : x<y) :
    ((∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) ∧ relation99 x y) ↔
      normal99 x y ∨ normal99 y x := by
  constructor
  · exact fun ⟨hs,hr⟩ => rankNormal99 hx hxy hs hr
  rintro (hn|hn)
  · obtain ⟨hs,hh⟩ := normalSupport99 hn
    exact ⟨hs,(rankBases99 hx hxy hs).mpr hh⟩
  obtain ⟨hs,h0,h2⟩ := normalSupport99 hn
  have ht (i : ℕ) (hi : i≤2) : same98 (x+i) (y+i) := fun p hp => (hs i hi p hp).symm
  exact ⟨ht,(rankBases99 hx hxy ht).mpr ⟨swapPowers99 h0,swapPowers99 h2⟩⟩

end Stage99
