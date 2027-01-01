import ScaleCommon97
import PairFirst97

/-! Quadratic splitting at the full reduced gap, including primes of the multiplier. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

def splitPrimes97 (L : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p∣L → p%8=1 ∨ p%8=7

theorem reducedTwo97 {a b : ℕ} (ha : 0<a) (hw : represents96 a b 2) :
    represents96 (part95 a b 1) (part95 b a 1) 2 := by
  obtain ⟨z,hz⟩ := hw
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  have hd : g * part95 a b 1=a := by
    unfold part95 g
    rw [pow_one,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hn : g * part95 b a 1=b := by
    unfold part95 g
    rw [pow_one,Nat.gcd_comm b a,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have he : z^2*2=g^2*(part95 a b 1*part95 b a 1) := by
    rw [hz,pow_two,←mul_mul_mul_comm g (part95 a b 1) g,hd,hn]
  have hv : g ∣ z*2 := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    rw [mul_pow,show z^2*2^2=z^2*2*2 by ring,he]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨v,hv⟩ := hv
  have h2 : v^2=2*(part95 a b 1*part95 b a 1) := by
    apply Nat.mul_left_cancel (show 0<g^2 by positivity)
    rw [←mul_pow,←hv,mul_pow,show z^2*2^2=2*(z^2*2) by ring,he]
    ring
  obtain ⟨w,hw⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2∣v^2 from h2 ▸ dvd_mul_right _ _)
  refine ⟨w,?_⟩
  rw [hw,show (2*w)^2=2*(w^2*2) by ring] at h2
  exact Nat.mul_left_cancel (by decide : 0<2) h2

theorem splitGap97 {a b : ℕ} (ha : 0<a) (hab : a<b) (hw : represents96 a b 2) :
    splitPrimes97 (part95 b a 1 - part95 a b 1) := by
  have hc : (part95 a b 1).Coprime (part95 b a 1) := by
    unfold part95
    rw [pow_one,pow_one,Nat.gcd_comm b a]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ ha)
  have he : part95 a b 1 < part95 b a 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a.gcd b)
    unfold part95
    rw [pow_one,pow_one,Nat.gcd_comm b a,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact hab
  have hh := reducedTwo97 ha hw
  intro p hp hd
  have h1 : ¬p∣part95 a b 1 := fun h =>
    hp.ne_one (Nat.eq_one_of_dvd_coprimes hc h
      ((Nat.dvd_sub_iff_left he.le h).mp hd))
  have h2 : ¬p∣part95 b a 1 :=
    fun h => h1 ((Nat.dvd_sub_iff_right he.le h).mp hd)
  have ho : p≠2 := by
    intro ht
    obtain ⟨v,hv⟩ := hh
    have hu : p∣part95 a b 1 * part95 b a 1 := by
      rw [←hv,ht]
      exact dvd_mul_left _ _
    exact (hp.dvd_mul.mp hu).elim h1 h2
  have := hp.eq_two_or_odd.resolve_left ho
  by_contra ht
  exact h1 (inertGap97 (x:=part95 a b 1) (y:=part95 b a 1) (i:=0)
    he hh hp (by omega) hd)


theorem splitStep97 {x y m i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i≤2)
    (hw : represents96 (x+i) (y+i) 2) : splitPrimes97 (reducedStep96 x y m) := by
  have he : reducedStep96 x y m ∣ localStep97 x y i := by
    rw [←commonStep97 hx hxy hm]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    · exact Nat.gcd_dvd_right _ _
    exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  exact fun p hp hd => splitGap97 (by omega : 0<x+i) (by omega : x+i<y+i) hw p hp (hd.trans he)

private theorem twoVal {a b : ℕ} (ha : 0<a) (hb : 0<b) (hw : represents96 a b 2) :
    (a.factorization 2+b.factorization 2)%2=1 := by
  obtain ⟨z,hz⟩ := hw
  have h : 0<z^2 := Nat.pos_of_mul_pos_right (hz.symm ▸ Nat.mul_pos ha hb : 0<z^2*2)
  have he := congrArg (fun u : ℕ => u.factorization 2) hz
  dsimp only at he
  rw [Nat.factorization_mul h.ne' (by decide),Nat.factorization_mul ha.ne' hb.ne',
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.prime_two.factorization_self] at he
  omega

private theorem eight {a b : ℕ} (ha : 0<a) (hb : 0<b) (hw : represents96 a b 2)
    (he : a%8=b%8) : 8∣a ∧ 8∣b := by
  have ho := twoVal ha hb hw
  have H (k : ℕ) (hk : k≤3) :
      k≤a.factorization 2 ↔ k≤b.factorization 2 := by
    rw [←Nat.prime_two.pow_dvd_iff_le_factorization ha.ne',
        ←Nat.prime_two.pow_dvd_iff_le_factorization hb.ne']
    exact (show a ≡ b [MOD 8] from he).dvd_iff (pow_dvd_pow 2 hk)
  have h1 := H 1 (by decide)
  have h2 := H 2 (by decide)
  have h3 := H 3 (by decide)
  exact ⟨(Nat.prime_two.pow_dvd_iff_le_factorization ha.ne' (k:=3)).mpr (by omega),
    (Nat.prime_two.pow_dvd_iff_le_factorization hb.ne' (k:=3)).mpr (by omega)⟩


/-- Conditions using just the upper block, the multiplier and the reduced step.
The other two positions have no odd jump at any odd prime. -/
def oneSpot97 (y m t k : ℕ) : Prop :=
  splitPrimes97 t ∧ ∃ i : ℕ, i≤2 ∧ i≠k ∧
    ((m%4=0 ∧ 24∣y+i ∧ (k=1 ∨ i=1 → 120∣y+i)) ∨
     (m%2=1 ∧ k=1 ∧ 30∣y+i))

theorem oneSpotNecessary97 {x y m k : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hk : k≤2) (hq : ∀ u : ℕ, u≤2 → u≠k → ¬oddChange97 x y u) :
    oneSpot97 y m (reducedStep96 x y m) k := by
  obtain ⟨i,j,hi,hj,hij,hik,hjk,hw,_,hg,h5,ho⟩ :=
    concentration97 hx hxy hm hs hk hq
  have h3 := (hs i hi 3 Nat.prime_three).mp hg.1
  have hv := hs i hi 5 (by decide)
  refine ⟨splitStep97 hx hxy hm hi hw,i,hi,hik,?_⟩
  rcases multiplierResidue96 hxy hm hs with ⟨he,h4⟩|he
  · have h8 := (eight (by omega : 0<x+i) (by omega : 0<y+i) hw (by omega)).2
    left
    refine ⟨h4,by omega,?_⟩
    intro ht
    have := h5 (by omega)
    omega
  · have ho' : m%2=1 := by omega
    obtain ⟨h1,h15⟩ := ho ho'
    exact Or.inr ⟨ho',h1,by omega⟩

end Stage97
