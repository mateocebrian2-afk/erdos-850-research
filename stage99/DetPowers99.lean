import DetSign99
import RankBases99
import SplitGap97

/-! Changes at odd primes on the left always have even order in rank five. -/
namespace Stage99
open Stage95 Stage96 Stage97 Stage98
set_option maxHeartbeats 1500000

private theorem oddSquare {A : ℕ} (h : ¬2∣A) : A^2 ≡ 1 [MOD 8] := by
  change A^2%8=1%8
  rw [pow_two,Nat.mul_mod]
  rcases (by omega : A%8=1 ∨ A%8=3 ∨ A%8=5 ∨ A%8=7) with h|h|h|h <;> rw [h]

private theorem oddExp {A a : ℕ} (h : ¬2∣A) (hp : A^a%4=3) :
    a%2=1 ∧ A^a%8=A%8 := by
  have hw : A^(2*(a/2)) ≡ 1 [MOD 8] := by
    rw [pow_mul]
    simpa using (oddSquare h).pow (a/2)
  have he : a%2=1 := by
    by_contra hn
    rw [show 2*(a/2)=a by omega] at hw
    change A^a%8=1%8 at hw
    omega
  refine ⟨he,?_⟩
  have ht := hw.mul_right A
  rw [one_mul,←pow_succ,show 2*(a/2)+1=a by omega] at ht
  exact ht

theorem signsOfPowers99 {A B a b c d : ℕ}
    (hA : ¬2∣A) (hB : ¬2∣B) (hcd : Nat.Coprime c d)
    (ha : A^a%4=3) (hb : A^b%4=3) (hc : B^c%4=1) (hd : B^d%4=1) :
    A%4=3 ∧ a%2=1 ∧ b%2=1 ∧ B%4=1 := by
  obtain ⟨h0,h1⟩ := oddExp hA ha
  have h2 := (oddExp hA hb).1
  refine ⟨by omega,h0,h2,?_⟩
  have aux {k : ℕ} (hk : k%2=1) (hv : B^k%4=1) : B%4=1 := by
    have hh := ((oddSquare hB).pow (k/2)).mul_right B
    rw [←pow_mul,←pow_succ,one_pow,one_mul,show 2*(k/2)+1=k by omega] at hh
    change B^k%8=B%8 at hh
    omega
  by_cases h : c%2=1
  · exact aux h hc
  apply aux _ hd
  by_contra hn
  have := Nat.eq_one_of_dvd_coprimes hcd (show 2∣c by omega) (by omega)
  omega

theorem rankLeftSquare99 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : relation99 x y) :
    oddPart99 x%8=oddPart99 y%8 ∧
    ∃ z : ℕ, oddPart99 x * oddPart99 y=z^2 := by
  have hc := rankResidues99 hx hxy hs hr
  have h8 := residues96 hs
  obtain ⟨h1,h2,_,_⟩ := flipCharacters99 hx (hx.trans hxy) hs (by omega)
  obtain ⟨A,a,b,_,hA,_,_,_,ha,hb⟩ := ((rankBases99 hx hxy hs).mp hr).1
  rw [ha] at h1
  rw [hb] at h2
  obtain ⟨hoa,hea⟩ := oddExp hA h1
  obtain ⟨hob,heb⟩ := oddExp hA h2
  rw [ha,hb]
  refine ⟨hea.trans heb.symm,A^((a+b)/2),?_⟩
  rw [←pow_mul,←pow_add,show (a+b)/2*2=a+b by omega]

theorem rankDichotomy99 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : relation99 x y) :
    (represents96 x y 1 ∧ 5∣y-x) ∨
    (represents96 x y 2 ∧ 3∣x ∧ splitPrimes97 (adjacent98 x y) ∧
     splitPrimes97 ((x+1).gcd (y+1))) := by
  obtain ⟨z,he⟩ := (rankLeftSquare99 hx hxy hs hr).2
  let k := x.factorization 2 + y.factorization 2
  have hp : x*y=2^k*z^2 := by
    rw [←he,show k=x.factorization 2 + y.factorization 2 by rfl,pow_add,
      mul_mul_mul_comm,oddFactor99,oddFactor99]
  by_cases h : k%2=0
  · have hh : represents96 x y 1 := by
      refine ⟨2^(k/2)*z,?_⟩
      rw [mul_one,mul_pow,←pow_mul,show k/2*2=k by omega,hp]
    exact .inl ⟨hh,squareEndFive97 hxy hs (j:=0) (by decide) hh⟩
  have hh : represents96 x y 2 := by
    refine ⟨2^(k/2)*z,?_⟩
    rw [mul_pow,←pow_mul,mul_right_comm,←pow_succ,show k/2*2+1=k by omega,hp]
  have hw := splitGap97 hx hxy hh
  change splitPrimes97 (localStep97 x y 0) at hw
  rw [(stepDet98 hx).1] at hw
  have hstep : 3∣y-x := by
    have h0 := hs 0 (by decide) 3 Nat.prime_three
    have h1 := hs 1 (by decide) 3 Nat.prime_three
    have h2 := hs 2 (by decide) 3 Nat.prime_three
    omega
  refine .inr ⟨hh, inertGap97 (i:=0) hxy hh Nat.prime_three (by decide) hstep,?_,?_⟩
  · exact fun p hp h => hw p hp (dvd_mul_of_dvd_left h _)
  exact fun p hp h => hw p hp (dvd_mul_of_dvd_right h _)

end Stage99
