import SplitGap97
import Moves97

/-! A character of a local step can force two changes of opposite
direction at one of the other two positions. -/
namespace Stage98
open Stage95 Stage96 Stage97
open scoped NumberTheorySymbols
set_option maxHeartbeats 1500000

theorem negativeFactor98 {z p : ℕ} (hz : 0<z) (hn : J(z | p) = -1) :
    ∃ r : ℕ, r.Prime ∧ J(r | p) = -1 ∧ z.factorization r % 2 = 1 := by
  by_contra ht
  have he : (∏ q ∈ z.primeFactors, q ^ z.factorization q) = z :=
    Nat.factorization_prod_pow_eq_self hz.ne'
  have prod (s : Finset ℕ) (hs : s ⊆ z.primeFactors) :
      0 ≤ J(↑(∏ r ∈ s, r ^ z.factorization r : ℕ) | p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r s hr ih =>
      rw [Finset.prod_insert hr,Nat.cast_mul,jacobiSym.mul_left]
      apply mul_nonneg _ (ih (fun q hq => hs (Finset.mem_insert_of_mem hq)))
      rw [Nat.cast_pow,jacobiSym.pow_left]
      rcases jacobiSym.trichotomy r p with h|h|h
      · rw [h]; positivity
      · rw [h,one_pow]; omega
      have hh := Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_self r s))
      have hu : z.factorization r % 2 ≠ 1 := fun hv => ht ⟨r,hh,h,hv⟩
      have hpar : Even (z.factorization r) := Nat.even_iff.mpr (by omega)
      rw [h,hpar.neg_one_pow]; omega
  have h := prod z.primeFactors (by exact fun _ h => h)
  rw [he,hn] at h
  omega

def opposite98 (x y k p : ℕ) : Prop :=
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧
    J(q | p) = -1 ∧ J(r | p) = -1 ∧
    (x+k).factorization q < (y+k).factorization q ∧
    (y+k).factorization r < (x+k).factorization r ∧
    ((x+k)*(y+k)).factorization q %2=1 ∧ ((x+k)*(y+k)).factorization r %2=1

theorem oppositeOfNegative98 {x y k p : ℕ} (hx : 0<x) (hxy : x<y)
    (hp : p.Prime) (hg : p∣y-x) (hd : ¬p∣x+k)
    (hn : J(part95 (x+k) (y+k) 1 | p) = -1) : opposite98 x y k p := by
  have ha : 0<x+k := by omega
  have hb : 0<y+k := by omega
  have he : ¬p∣y+k := fun h =>
    hd ((Nat.dvd_sub_iff_right (by omega : x+k≤y+k) h).mp
      (by rwa [show y+k-(x+k)=y-x by omega]))
  have hstep : step97 p (y+k) = p := by
    rw [step97,(hp.coprime_iff_not_dvd.mpr he).gcd_eq_one,Nat.div_one]
  have h := jumpGap97 ha (show x+k<y+k by omega)
    (show p∣y+k-(x+k) by rwa [show y+k-(x+k)=y-x by omega])
  rw [hstep] at h
  have hm := (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)).symm.trans hn
  obtain ⟨r,hr,hr',hrv⟩ := negativeFactor98 (partPos95 ha _ _) hn
  obtain ⟨q,hq,hq',hqv⟩ := negativeFactor98 (partPos95 hb _ _) hm
  rw [reducedJump97 ha hb] at hrv
  rw [reducedJump97 hb ha] at hqv
  unfold opposite98
  rw [Nat.factorization_mul ha.ne' hb.ne']
  simp only [Finsupp.add_apply]
  exact ⟨q,r,hq,hr,by rintro rfl; omega,hq',hr',by omega,by omega,by omega,by omega⟩

theorem threeStep98 {x y m i j k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hi : i≤2) (hj : j≤2) (hk : k≤2) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    edge96 x * localStep97 x y i * part95 (x+j) (y+j) 1 * part95 (x+k) (y+k) 1 =
    reducedStep96 x y m * ((x+j)*(x+k)) := by
  have he := scaleEq96 hx hxy hm
  rw [scale96,←splitGap95 x y,mul_comm (edge96 x),mul_assoc,
    mul_left_comm (reducedStep96 x y m)] at he
  have hv := Nat.mul_left_cancel (tailPos95 hx y 1) he
  let g (l : ℕ) := Nat.gcd (x+l) (y+l)
  have eg : mass95 x y = g i * g j * g k := by
    unfold mass95 g
    rcases (show i=0 ∧ j=1 ∧ k=2 ∨ i=0 ∧ j=2 ∧ k=1 ∨ i=1 ∧ j=0 ∧ k=2 ∨
      i=1 ∧ j=2 ∧ k=0 ∨ i=2 ∧ j=0 ∧ k=1 ∨ i=2 ∧ j=1 ∧ k=0 by omega) with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp only [Nat.add_zero] <;> ring
  have ed (l : ℕ) : g l * part95 (x+l) (y+l) 1=x+l := by
    unfold g part95
    rw [pow_one,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have en : g i * part95 (y+i) (x+i) 1=y+i := by
    unfold g part95
    rw [pow_one,Nat.gcd_comm (y+i),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have em : g i * localStep97 x y i = y-x := by
    rw [localStep97,Nat.mul_sub,en,ed]
    omega
  rw [eg,←em] at hv
  have h : edge96 x * localStep97 x y i = reducedStep96 x y m * (g j*g k) := by
    apply Nat.mul_left_cancel (show 0<g i from Nat.gcd_pos_of_pos_left _ (by omega))
    convert hv using 1 <;> ring
  rw [h]
  conv_rhs => rw [←ed j,←ed k]
  ring

/-- A negative cross character at slot i forces two opposite odd changes at
a single one of the two remaining slots. -/
theorem signed98 {x y m i j k p : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hi : i≤2) (hj : j≤2) (hk : k≤2) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hp : p.Prime) (hp2 : p≠2) (hd : p∣x+i) (hg : p∣y-x)
    (hn : J(↑(edge96 x * localStep97 x y i * reducedStep96 x y m : ℕ) *
      ((j:ℤ)-i)*((k:ℤ)-i) | p) = -1) :
    opposite98 x y j p ∨ opposite98 x y k p := by
  have h1 (l : ℕ) : J(↑(x+l:ℕ) | p)=J((l:ℤ)-i | p) := by
    apply jacobiSym.mod_left'
    change (↑(x+l:ℕ):ℤ) ≡ (l:ℤ)-i [ZMOD p]
    rw [Int.modEq_iff_dvd,show (l:ℤ)-i-↑(x+l:ℕ) = -(↑(x+i:ℕ):ℤ) by push_cast; ring]
    exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hd)
  have h2 := congrArg (fun z : ℕ => J(z | p)) (threeStep98 hx hxy hm hi hj hk hij hik hjk)
  simp only [Nat.cast_mul,jacobiSym.mul_left,h1] at h2 hn
  have ht : J(part95 (x+j) (y+j) 1 | p) = -1 ∨ J(part95 (x+k) (y+k) 1 | p) = -1 := by
    have hu : (J(edge96 x | p)*J(localStep97 x y i | p))^2 *
        J(part95 (x+j) (y+j) 1 | p) * J(part95 (x+k) (y+k) 1 | p) = -1 := by
      calc
        _ = (J(edge96 x | p)*J(localStep97 x y i | p)) *
            (J(edge96 x | p)*J(localStep97 x y i | p) *
              J(part95 (x+j) (y+j) 1 | p) * J(part95 (x+k) (y+k) 1 | p)) := by ring
        _ = -1 := by rw [h2]; convert hn using 1; ring
    by_contra! h
    have hj0 := jacobiSym.trichotomy (part95 (x+j) (y+j) 1) p
    have hk0 := jacobiSym.trichotomy (part95 (x+k) (y+k) 1) p
    have hpos : 0≤J(part95 (x+j) (y+j) 1 | p) := by omega
    have hpos' : 0≤J(part95 (x+k) (y+k) 1 | p) := by omega
    have := mul_nonneg (mul_nonneg (sq_nonneg (J(edge96 x | p)*J(localStep97 x y i | p))) hpos) hpos'
    omega
  have no (l : ℕ) (hl : l≤2) (h : i≠l) : ¬p∣x+l := by
    intro hd'
    have h3 := hp.two_le
    rcases lt_or_gt_of_ne h with hlt|hlt
    · have := Nat.le_of_dvd (by omega : 0<x+l-(x+i)) (Nat.dvd_sub hd' hd)
      omega
    have := Nat.le_of_dvd (by omega : 0<x+i-(x+l)) (Nat.dvd_sub hd hd')
    omega
  exact ht.imp (oppositeOfNegative98 hx hxy hp hg (no j hj hij))
    (oppositeOfNegative98 hx hxy hp hg (no k hk hik))

end Stage98
