import Pell96
import Mathlib.Data.Nat.ModEq

/-! A one-sided support obstruction for all Pell pairs in the same square class. -/
namespace Stage96
set_option maxHeartbeats 1500000

private theorem residue (W g k : ℕ) :
    cos96 W g k ≡ W^k [MOD g] ∧ W*sin96 W g k ≡ k*W^k [MOD g] := by
  induction k with
  | zero => simp; exact ⟨Nat.ModEq.refl _,Nat.ModEq.refl _⟩
  | succ k ih =>
    rw [cosSucc96,sinSucc96]
    constructor
    · have h : g*sin96 W g k ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa only [add_zero,pow_succ'] using (ih.1.mul_left W).add h
    · calc
        W*(cos96 W g k+W*sin96 W g k) = W*cos96 W g k+W*(W*sin96 W g k) := by ring
        _ ≡ W*W^k+W*(k*W^k) [MOD g] := (ih.1.mul_left W).add (ih.2.mul_left W)
        _ = (k+1)*W^(k+1) := by ring

private theorem notRoot {W g p : ℕ} (hg : W^2=g+1) (hp : p.Prime)
    (h : p ∣ g) : ¬ p ∣ W := by
  intro hd
  have hh : p ∣ g+1 := hg ▸ dvd_pow hd (by decide : 2 ≠ 0)
  exact hp.not_dvd_one ((Nat.dvd_add_right h).mp hh)

private theorem index {W g k p : ℕ} (hg : W^2=g+1) (hp : p.Prime)
    (h : p ∣ g) (hs : p ∣ sin96 W g k) : p ∣ k := by
  have h1 := ((residue W g k).2.dvd_iff h).mp (dvd_mul_of_dvd_right hs W)
  exact (hp.dvd_mul.mp h1).resolve_right (fun hd => notRoot hg hp h (hp.dvd_of_dvd_pow hd))

private theorem sinDvd {i n : ℕ} (hi : i ∣ n) (W g : ℕ) :
    sin96 W g i ∣ sin96 W g n := by
  obtain ⟨m,rfl⟩ := hi
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add,mul_one,(addition96 W g (i*m) i).2]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

private theorem cosLarge {W : ℕ} (hw : 1<W) (g i : ℕ) :
    0 < cos96 W g i ∧ (0<i → 1 < cos96 W g i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [cosSucc96]
    have := Nat.le_mul_of_pos_right W ih.1
    omega

private theorem oddSplit {W g : ℕ} (hg : W^2=g+1) (hw : 1<W) (j : ℕ) :
    sin96 W g (j+j+1) = (cos96 W g j+(W-1)*sin96 W g j) *
      (cos96 W g j+(W+1)*sin96 W g j) := by
  rw [sinSucc96,(addition96 W g j j).1,(addition96 W g j j).2]
  have h : (W-1)*(W+1) = g := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ W)
    nlinarith
  have h1 := Nat.sub_add_cancel (by omega : 1 ≤ W)
  nlinarith only [congrArg (· * (sin96 W g j)^2) h,
    congrArg (· * (cos96 W g j * sin96 W g j)) h1]

/-- Each nontrivial multiple of a Pell point has a prime outside the
    original radicand. The index need not itself be prime. -/
theorem freshPell96 {W g k : ℕ} (hw : 1<W) (hg : W^2=g+1) (hk : 1<k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ sin96 W g k ∧ ¬ p ∣ g := by
  by_contra! h
  obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd hk.ne'
  have all (p : ℕ) (hp : p.Prime) (hd : p ∣ sin96 W g q) : p ∣ g :=
    h p hp (hd.trans (sinDvd hqk W g))
  rcases hq.eq_two_or_odd with e|e
  · subst q
    obtain ⟨p,hp,hpw⟩ := Nat.exists_prime_and_dvd hw.ne'
    have h2 : p ∣ sin96 W g 2 := by
      rw [sinSucc96,cosOne96,sinOne96,mul_one]
      exact dvd_add hpw hpw
    exact notRoot hg hp (all p hp h2) hpw
  have two := hq.two_le
  let j := q/2
  have hj : 0<j := by unfold j; omega
  have he : q = j+j+1 := by unfold j; omega
  let C := cos96 W g j
  let S := sin96 W g j
  have hC : 1<C := (cosLarge hw g j).2 hj
  have factor (r : ℕ) (hr : 1<r) (hd : r ∣ sin96 W g q) : q ∣ r := by
    obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd hr.ne'
    have hv := hpr.trans hd
    have ep := (Nat.prime_dvd_prime_iff_eq hp hq).mp (index hg hp (all p hp hv) hv)
    exact ep ▸ hpr
  have hl : q ∣ C+(W-1)*S := by
    apply factor _ (by omega)
    rw [he,oddSplit hg hw j]
    exact dvd_mul_right _ _
  have hu : q ∣ C+(W+1)*S := by
    apply factor _ (by omega)
    rw [he,oddSplit hg hw j]
    exact dvd_mul_left _ _
  have ht : q ∣ 2*S := by
    apply (Nat.dvd_add_right hl).mp
    rw [add_assoc, ← add_mul, show W-1+2 = W+1 by omega]
    exact hu
  have hqs : q ∣ S := (hq.dvd_mul.mp ht).resolve_left (fun h2 =>
    absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2) (by omega))
  have hqc : q ∣ C := (Nat.dvd_add_left (dvd_mul_of_dvd_right hqs _)).mp hl
  have h1 : q ∣ g*S^2+1 := by
    change q ∣ g*(sin96 W g j)^2+1
    rw [←norm96 hg j]
    exact dvd_pow hqc (by decide)
  exact hq.not_dvd_one ((Nat.dvd_add_right
    (dvd_mul_of_dvd_right (dvd_pow hqs (by decide : 2 ≠ 0)) g)).mp h1)

/-- One-sided Størmer obstruction. If X²−1 and Y²−1 have the same square class,
    then the larger one contains a prime absent from the smaller. -/
theorem stormer96 {A B X Y : ℕ} (hA : X^2=A+1) (hB : Y^2=B+1)
    (hx : 1<X) (hxy : X<Y) (hs : IsSquare (A*B)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ B ∧ ¬ p ∣ A := by
  obtain ⟨W,hw,hwx,hg⟩ := commonPell96 hA hB hx hxy hs
  obtain ⟨a,b,_,hb,_⟩ := splitSquares96 (by nlinarith : 0<A) (by nlinarith : 0<B) hs
  rw [hb] at hB
  obtain ⟨k,hk,hb'⟩ := pellPowers96 hw hg hB
  have hgt : 1<k := by
    by_contra! h
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp only [cosZero96,cosOne96] at hk <;> omega
  obtain ⟨p,hp,hd,hn⟩ := freshPell96 hw hg hgt
  have hpB : p ∣ B := by
    rw [hb,hb']
    exact dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _
  exact ⟨p,hp,hpB,fun hpA => hn (Nat.dvd_gcd hpA hpB)⟩

/-- The gap between entries of a triple may be either one or two.
    It suffices to compare the supports of the two products. -/
theorem squarePair96 {x y h : ℕ} (hx : 0<x) (hxy : x<y) (hh : h=1 ∨ h=2)
    (hs : IsSquare (x*(x+h)*(y*(y+h)))) :
    ∃ p : ℕ, p.Prime ∧ p ∣ y*(y+h) ∧ ¬ p ∣ x*(x+h) := by
  obtain ⟨m,hm,hu⟩ : ∃ m : ℕ, m*h=2 ∧ 0<m := by
    rcases hh with rfl|rfl
    · exact ⟨2,rfl,by decide⟩
    exact ⟨1,rfl,by decide⟩
  have he (z : ℕ) : (m*z+1)^2=m^2*(z*(z+h))+1 := by
    nlinarith only [congrArg (· * (m*z)) hm]
  have hs' : IsSquare (m^2*(x*(x+h))*(m^2*(y*(y+h)))) := by
    obtain ⟨s,h⟩ := hs
    refine ⟨m^2*s,?_⟩
    rw [show m^2*s*(m^2*s)=m^4*(s*s) by ring,←h]
    ring
  obtain ⟨p,hp,hB,hA⟩ := stormer96 (he x) (he y) (by nlinarith) (by nlinarith) hs'
  have hn : ¬ p ∣ m^2 := fun hd => hA (dvd_mul_of_dvd_left hd _)
  exact ⟨p,hp,(hp.dvd_mul.mp hB).resolve_left hn,fun hd => hA (dvd_mul_of_dvd_right hd _)⟩

/-- At each of the three pairs, equality of square classes is impossible
    even assuming only the upper-to-lower inclusion. -/
theorem distinctClasses96 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → p∣x+i)
    (i j : ℕ) (hij : i<j) (hj : j≤2) :
    ¬ IsSquare (((x+i)*(y+i))*((x+j)*(y+j))) := by
  intro h
  have hh : j-i=1 ∨ j-i=2 := by omega
  have he (z : ℕ) : z+i+(j-i)=z+j := by omega
  have h' : IsSquare ((x+i)*(x+i+(j-i))*((y+i)*(y+i+(j-i)))) := by
    rw [he,he,mul_mul_mul_comm]
    exact h
  obtain ⟨p,hp,hu,hl⟩ := squarePair96 (by omega : 0<x+i) (by omega : x+i<y+i) hh h'
  rw [he] at hu hl
  apply hl
  rcases hp.dvd_mul.mp hu with hu|hu
  · exact dvd_mul_of_dvd_left (hs i (by omega) p hp hu) _
  exact dvd_mul_of_dvd_right (hs j hj p hp hu) _

open Stage95

private theorem scaleEntry (a b : ℕ) :
    a*b = (Nat.gcd a b)^2*(part95 a b 1*part95 b a 1) := by
  unfold part95
  rw [pow_one,pow_one,Nat.gcd_comm b a,pow_two,mul_mul_mul_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

/-- Square classes of the reduced products dᵢ nᵢ are pairwise distinct. -/
theorem reducedClasses96 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → p∣x+i)
    (i j : ℕ) (hij : i<j) (hj : j≤2) :
    ¬ IsSquare ((part95 (x+i) (y+i) 1 * part95 (y+i) (x+i) 1) *
      (part95 (x+j) (y+j) 1 * part95 (y+j) (x+j) 1)) := by
  rintro ⟨s,he⟩
  apply distinctClasses96 hx hxy hs i j hij hj
  rw [scaleEntry (x+i) (y+i),scaleEntry (x+j) (y+j),mul_mul_mul_comm,he]
  refine ⟨Nat.gcd (x+i) (y+i)*Nat.gcd (x+j) (y+j)*s,?_⟩
  ring

end Stage96
