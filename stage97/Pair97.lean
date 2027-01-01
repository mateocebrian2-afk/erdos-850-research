import Odd96
import Residue96

/-! A constraint on matches in which odd changes at odd primes are
concentrated in a single position. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

def oddChange97 (x y i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p≠2 ∧ ((x+i)*(y+i)).factorization p % 2 = 1

private theorem quiet {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (h : ¬∃ p : ℕ, p.Prime ∧ p≠2 ∧ (a*b).factorization p % 2 = 1) :
    represents96 a b 1 ∨ represents96 a b 2 := by
  obtain ⟨w,t,hw,ht,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos ha hb)
  have sub : w.primeFactors ⊆ Nat.primeFactors 2 := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have h1 := Nat.factorization_eq_one_of_squarefree hs pr (Nat.dvd_of_mem_primeFactors hp)
    by_cases h2 : p=2
    · exact Nat.mem_primeFactors.mpr ⟨pr,by rw [h2],by decide⟩
    exfalso
    refine h ⟨p,pr,h2,?_⟩
    rw [←he,Nat.factorization_mul (by positivity) hw.ne',Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,h1]
    omega
  have d := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd 2)
  have d' : w ∣ 2 := by simpa only [id_eq,Nat.prod_primeFactors_of_squarefree hs] using d
  rcases (Nat.dvd_prime Nat.prime_two).mp d' with rfl|rfl
  · exact Or.inl ⟨t,he⟩
  exact Or.inr ⟨t,he⟩

private theorem same {a b c d w : ℕ} (h : represents96 a b w)
    (h' : represents96 c d w) : IsSquare ((a*b)*(c*d)) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := h'
  refine ⟨t*u*w,?_⟩
  rw [←ht,←hu]
  ring

/-- Two positions with no odd changes at odd primes have classes 1 and 2,
in some order. Upper-to-lower support inclusion suffices. -/
theorem quietPair97 {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : upperRad95 y ∣ y-x) (hij : i<j) (hj : j≤2)
    (ha : ¬oddChange97 x y i) (hb : ¬oddChange97 x y j) :
    (represents96 (x+i) (y+i) 2 ∧ represents96 (x+j) (y+j) 1) ∨
    (represents96 (x+j) (y+j) 2 ∧ represents96 (x+i) (y+i) 1) := by
  have h := distinctClasses96 hx hxy ((upperInclusion95 hxy).mpr hr) i j hij hj
  unfold oddChange97 at ha hb
  rcases quiet (by omega : 0<x+i) (by omega : 0<y+i) ha with ha|ha <;>
    rcases quiet (by omega : 0<x+j) (by omega : 0<y+j) hb with hb|hb
  · exact (h (same ha hb)).elim
  · exact Or.inr ⟨hb,ha⟩
  · exact Or.inl ⟨ha,hb⟩
  exact (h (same ha hb)).elim

/-- Every prime inert in ℚ(√2) dividing the gap must lie at a position
of square class 2. This also applies to primes from the multiplier. -/
theorem inertGap97 {x y i p : ℕ} (hxy : x<y)
    (hw : represents96 (x+i) (y+i) 2)
    (hp : p.Prime) (hb : p%8=3 ∨ p%8=5) (hd : p∣y-x) : p∣x+i := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ := hw
  have he := ((Nat.modEq_iff_dvd' hxy.le).mpr hd).add_right i
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have hu : (t : ZMod p)^2*2 = (↑(x+i:ℕ) : ZMod p)^2 := by
    have eq := congrArg (fun z : ℕ => (z : ZMod p)) ht
    dsimp only at eq
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_mul,←hm,←pow_two] at eq
    exact eq
  by_contra hn
  have hx : (↑(x+i:ℕ) : ZMod p) ≠ 0 := fun h => hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have ht0 : (t : ZMod p) ≠ 0 := by
    intro h
    apply pow_ne_zero 2 hx
    rw [←hu,h]
    simp
  have hh : IsSquare (2 : ZMod p) := by
    refine ⟨(↑(x+i:ℕ) : ZMod p)/t,?_⟩
    rw [←pow_two,div_pow,eq_div_iff (pow_ne_zero 2 ht0),mul_comm]
    exact hu
  have := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mp hh
  omega

theorem centerOdd97 {x y m : ℕ} (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (ho : m%2=1) : oddChange97 x y 1 := by
  have hres := multiplierResidue96 hxy hm hs
  have hx : ((x+1)*(y+1))%8=7 := by
    rw [Nat.mul_mod]
    rcases (show ((x+1)%8=1 ∧ (y+1)%8=7) ∨ ((x+1)%8=7 ∧ (y+1)%8=1) by omega)
      with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h']
  by_contra hn
  unfold oddChange97 at hn
  have tab : ∀ t : Fin 8, (t.val^2*1)%8≠7 ∧ (t.val^2*2)%8≠7 := by decide
  rcases quiet (by omega : 0<x+1) (by omega : 0<y+1) hn with ⟨t,ht⟩|⟨t,ht⟩
  · have eq := ((Nat.mod_modEq t 8).pow 2).mul_right 1
    rw [ht] at eq
    exact (tab ⟨t%8,by omega⟩).1 (eq.trans (show (x+1)*(y+1) ≡ 7 [MOD 8] from hx))
  have eq := ((Nat.mod_modEq t 8).pow 2).mul_right 2
  rw [ht] at eq
  exact (tab ⟨t%8,by omega⟩).2 (eq.trans (show (x+1)*(y+1) ≡ 7 [MOD 8] from hx))

/-- If 5 misses the difference in a match, the residues of the starts
are 1 and 2, in some order. Both endpoint products are then 2 modulo 5.
An endpoint in class 1 therefore forces the gap to be a multiple of 5. -/
theorem squareEndFive97 {x y j : ℕ} (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hj : j=0 ∨ j=2) (hw : represents96 (x+j) (y+j) 1) :
    5∣y-x := by
  obtain ⟨t,ht⟩ := hw
  have ha := hs 0 (by decide) 5 (by decide)
  have hb := hs 1 (by decide) 5 (by decide)
  have hc := hs 2 (by decide) 5 (by decide)
  by_contra hn
  have hp : (x+j)%5=1 ∧ (y+j)%5=2 ∨ (x+j)%5=2 ∧ (y+j)%5=1 ∨
      (x+j)%5=3 ∧ (y+j)%5=4 ∨ (x+j)%5=4 ∧ (y+j)%5=3 := by omega
  have h2 : (x+j)*(y+j)%5=2 := by
    rw [Nat.mul_mod]
    rcases hp with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h']
  have tab : ∀ u : Fin 5, (u.val^2)%5≠2 := by decide
  rw [←ht,mul_one,Nat.pow_mod] at h2
  exact tab ⟨t%5,by omega⟩ h2

/-- All gap primes inert in ℚ(√2) are concentrated at one position.
The position is uniquely specified by reduction modulo 3. -/
def inertPosition97 (x y i : ℕ) : Prop :=
  3∣x+i ∧ ∀ p : ℕ, p.Prime → (p%8=3 ∨ p%8=5) → p∣y-x → p∣x+i

private theorem threeGap {x y : ℕ} (hxy : x<y) (hr : upperRad95 y ∣ y-x) :
    3∣y-x := by
  have h := (upperInclusion95 hxy).mpr hr
  have h0 := h 0 (by decide) 3 Nat.prime_three
  have h1 := h 1 (by decide) 3 Nat.prime_three
  have h2 := h 2 (by decide) 3 Nat.prime_three
  omega

/-- Uniform restriction for any two quiet positions, in either order. -/
theorem twoQuiet97 {x y k : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : upperRad95 y ∣ y-x) (hk : k≤2)
    (hq : ∀ u : ℕ, u≤2 → u≠k → ¬oddChange97 x y u) :
    ∃ i j : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ i≠k ∧ j≠k ∧
      represents96 (x+i) (y+i) 2 ∧ represents96 (x+j) (y+j) 1 ∧
      inertPosition97 x y i := by
  obtain ⟨a,b,hab,hb,ha',hb'⟩ :
      ∃ a b : ℕ, a<b ∧ b≤2 ∧ a≠k ∧ b≠k := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    exact ⟨0,1,by decide⟩
  have hi {i : ℕ} (hw : represents96 (x+i) (y+i) 2) : inertPosition97 x y i :=
    ⟨inertGap97 hxy hw Nat.prime_three (by decide) (threeGap hxy hr),
      fun _ hp hs => inertGap97 hxy hw hp hs⟩
  rcases quietPair97 hx hxy hr hab hb (hq a (by omega) ha') (hq b hb hb') with
    ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨a,b,by omega,hb,hab.ne,ha',hb',h1,h2,hi h1⟩
  exact ⟨b,a,hb,by omega,hab.ne',hb',ha',h1,h2,hi h1⟩

/-- A match with all odd-prime parity changes confined to one slot
forces concentration at a different slot of all gap primes 3 or 5 mod 8.
If the multiplier is odd, the changes are central, and the same
endpoint is divisible by 3 and 5. -/
theorem concentration97 {x y m k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hk : k≤2) (hq : ∀ u : ℕ, u≤2 → u≠k → ¬oddChange97 x y u) :
    ∃ i j : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ i≠k ∧ j≠k ∧
      represents96 (x+i) (y+i) 2 ∧ represents96 (x+j) (y+j) 1 ∧
      inertPosition97 x y i ∧ (j≠1 → 5∣x+i) ∧ (m%2=1 → k=1 ∧ 15∣x+i) := by
  obtain ⟨i,j,hi,hj,hij,hik,hjk,hwi,hwj,hg⟩ :=
    twoQuiet97 hx hxy (show upperRad95 y∣y-x by rw [hm]; exact dvd_mul_left _ _) hk hq
  have hf (hne : j≠1) : 5∣x+i :=
    hg.2 5 (by decide) (by decide) (squareEndFive97 hxy hs (by omega) hwj)
  refine ⟨i,j,hi,hj,hij,hik,hjk,hwi,hwj,hg,hf,?_⟩
  intro ho
  have he : k=1 := by
    by_contra hk'
    exact hq 1 (by decide) (Ne.symm hk') (centerOdd97 hxy hm hs ho)
  have h5 := hf (by omega)
  have h3 := hg.1
  omega

end Stage97
