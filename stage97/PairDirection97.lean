import Pair97
import RiseMultiplier96

/-! The direction of a forced odd change with an odd multiplier
and both endpoints quiet at odd primes. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

private theorem factorThree {u : ℕ} (h : u%4=3) :
    ∃ p : ℕ, p.Prime ∧ p∣u ∧ p%4=3 := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show u≠1 by omega)
    by_cases h3 : p%4=3
    · exact ⟨p,hp,hd,h3⟩
    obtain ⟨v,hv⟩ := hd
    have hu : v<u := by
      have hh := Nat.mul_le_mul_right v hp.two_le
      have hv' : 0<v := Nat.pos_of_mul_pos_left (hv ▸ (show 0<u by omega) : 0<p*v)
      omega
    have he : ¬2∣p := by
      intro hq
      have := hq.trans (show p∣u from ⟨v,hv⟩)
      omega
    have h1 : p%4=1 := by omega
    rw [hv,Nat.mul_mod,h1,one_mul,Nat.mod_mod] at h
    obtain ⟨q,hq,hqv,hqq⟩ := ih v hu h
    exact ⟨q,hq,hqv.trans (by rw [hv]; exact dvd_mul_left _ _),hqq⟩

private theorem oddFactor {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (h : part95 a b 1 % 4=3) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p∣a ∧
      b.factorization p < a.factorization p ∧ (a*b).factorization p%2 = 1 := by
  obtain ⟨w,t,hw,ht,e,hs⟩ := Nat.sq_mul_squarefree_of_pos (partPos95 ha b 1)
  have he : w%4=3 := by
    have tab : ∀ i j : Fin 4, (i.val^2*j.val)%4=3 → j.val=3 := by decide
    have em := ((Nat.mod_modEq t 4).pow 2).mul (Nat.mod_modEq w 4)
    rw [e] at em
    exact tab ⟨t%4,by omega⟩ ⟨w%4,by omega⟩ (em.trans
      (show part95 a b 1 ≡ 3 [MOD 4] from h))
  obtain ⟨p,hp,hd,h3⟩ := factorThree he
  have hn := Nat.factorization_eq_one_of_squarefree hs hp hd
  have hv : (part95 a b 1).factorization p % 2 = 1 := by
    rw [←e,Nat.factorization_mul (by positivity) hw.ne',Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hn]
    omega
  unfold part95 at hv
  rw [pow_one,Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd ha.ne' hb.ne',
    Finsupp.tsub_apply,Finsupp.inf_apply] at hv
  refine ⟨p,hp,h3,Nat.dvd_of_factorization_pos (by omega),by omega,?_⟩
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]
  omega

private theorem partMul (a b : ℕ) : part95 a b 1 * Nat.gcd a b = a := by
  unfold part95
  rw [pow_one]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

private theorem low {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (he : a%4=2) (hf : 2∣b)
    (hq : ¬∃ p : ℕ, p.Prime ∧ p≠2 ∧ (a*b).factorization p % 2 = 1) :
    Nat.gcd a b % 8 = a%8 := by
  have hg := Nat.dvd_gcd (show 2∣a by omega) hf
  have h2 : ¬2∣part95 a b 1 := by
    intro hd
    have hh := mul_dvd_mul hd hg
    rw [partMul] at hh
    omega
  have hd : part95 a b 1 % 4=1 := by
    by_contra hn
    obtain ⟨p,hp,h3,_,_,hv⟩ := oddFactor ha hb (by omega)
    exact hq ⟨p,hp,by omega,hv⟩
  have heq : ∃ k : ℕ, part95 a b 1=1+4*k := ⟨part95 a b 1/4,by omega⟩
  obtain ⟨k,hk⟩ := heq
  have h8 : 8 ∣ 4*k*Nat.gcd a b := by
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl 4) hg) k
  have hh := partMul a b
  rw [hk,add_mul,one_mul] at hh
  omega

private theorem lowGcd {x y i : ℕ} (hx : 0<x) (hy : 0<y)
    (he : ((x+i)%8=2 ∧ (y+i)%8=0) ∨ ((x+i)%8=0 ∧ (y+i)%8=2) ∨
      ((x+i)%8=6 ∧ (y+i)%8=0) ∨ ((x+i)%8=0 ∧ (y+i)%8=6))
    (hq : ¬oddChange97 x y i) :
    Nat.gcd (x+i) (y+i) % 8 = (x+i+y+i)%8 := by
  unfold oddChange97 at hq
  by_cases h : (x+i)%4=2
  · rw [low (by omega) (by omega) h (by omega) hq]
    omega
  rw [mul_comm] at hq
  rw [Nat.gcd_comm,low (by omega) (by omega) (by omega) (by omega) hq]
  omega

private theorem scaled {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (he : 2∣x) :
    2*part95 (y+1) (x+1) 1 =
      2*part95 (x+1) (y+1) 1 + reducedStep96 x y m * (Nat.gcd x y * Nat.gcd (x+2) (y+2)) := by
  have hh := scaleEq96 hx hxy hm
  rw [scale96,edge96,Nat.gcd_eq_right he,←splitGap95 x y] at hh
  have hu : 2*(y-x) = reducedStep96 x y m * mass95 x y := by
    apply Nat.mul_left_cancel (tailPos95 hx y 1)
    convert hh using 1 <;> ring
  unfold mass95 at hu
  have hn := partMul (y+1) (x+1)
  rw [Nat.gcd_comm] at hn
  have hd := partMul (x+1) (y+1)
  apply Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left (y+1) (show 0<x+1 by omega))
  rw [add_mul,mul_assoc 2 _ _,mul_assoc 2 (part95 (x+1) (y+1) 1) _,hn,hd]
  rw [show reducedStep96 x y m * (Nat.gcd x y * Nat.gcd (x+2) (y+2)) * Nat.gcd (x+1) (y+1) =
    reducedStep96 x y m * (Nat.gcd x y * Nat.gcd (x+1) (y+1) * Nat.gcd (x+2) (y+2)) by ring,←hu]
  omega

private theorem residueStep {n d g t a b : ℕ}
    (h : 2*n = 2*d+t*(a*b)) (hu : (n+d)*g%8=0) (hg : g%2=1)
    (ha : a%8=6) (hb : b%8=2) :
    d%4=t%4 ∧ (n+t)%4=0 := by
  have tab : ∀ i j : Fin 8, i.val*j.val%8=0 → j.val%2=1 → i.val=0 := by decide
  rw [Nat.mul_mod] at hu
  have hs : (n+d)%8=0 := tab ⟨(n+d)%8,by omega⟩ ⟨g%8,by omega⟩ hu (by dsimp; omega)
  obtain ⟨v,hv⟩ : ∃ v, a*b=12+16*v := by
    obtain ⟨r,hr⟩ : ∃ r, a=6+8*r := ⟨a/8,by omega⟩
    obtain ⟨s,hq⟩ : ∃ s, b=2+8*s := ⟨b/8,by omega⟩
    exact ⟨3*s+r+4*r*s,by rw [hr,hq]; ring⟩
  rw [hv,show t*(12+16*v)=12*t+16*(t*v) by ring] at h
  omega

/-- At odd multipliers with quiet endpoints the reduced central denominator
has the residue of the reduced step modulo 4. The central numerator has
the opposite residue. -/
theorem centerSigns97 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (ho : m%2=1) (h0 : ¬oddChange97 x y 0) (h2 : ¬oddChange97 x y 2) :
    part95 (x+1) (y+1) 1 %4 = reducedStep96 x y m %4 ∧
    (part95 (y+1) (x+1) 1 + reducedStep96 x y m)%4 = 0 := by
  have hr := multiplierResidue96 hxy hm hs
  have ha := lowGcd hx (hx.trans hxy) (i:=0) (by omega) h0
  simp only [Nat.add_zero] at ha
  have hb := lowGcd hx (hx.trans hxy) (i:=2) (by omega) h2
  have hd := Nat.gcd_dvd_left (x+1) (y+1)
  have he : ¬2∣Nat.gcd (x+1) (y+1) := by
    intro h
    have := h.trans hd
    omega
  have hu := partMul (y+1) (x+1)
  rw [Nat.gcd_comm] at hu
  refine residueStep (g:=Nat.gcd (x+1) (y+1)) (scaled hx hxy hm (by omega)) ?_ (by omega)
    (by omega) (by omega)
  rw [add_mul,hu,partMul]
  omega

/-- A 7 mod 8 prime must undergo an odd change in the center. The residue
of the reduced multiplier specifies its direction. -/
theorem centerDirection97 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (ho : m%2=1) (h0 : ¬oddChange97 x y 0) (h2 : ¬oddChange97 x y 2) :
    ∃ p : ℕ, p.Prime ∧ p%8=7 ∧ p∣x+1 ∧ p∣y+1 ∧
      ((x+1)*(y+1)).factorization p%2=1 ∧
      ((reducedStep96 x y m%4=1 ∧ (x+1).factorization p < (y+1).factorization p) ∨
       (reducedStep96 x y m%4=3 ∧ (y+1).factorization p < (x+1).factorization p)) := by
  obtain ⟨hd,hn⟩ := centerSigns97 hx hxy hm hs ho h0 h2
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  obtain ⟨i,_,hi,_,_,hne,_,hw,_,_⟩ := twoQuiet97 hx hxy hr (k:=1) (by decide)
    (fun u hu hu' => by rcases (show u=0 ∨ u=2 by omega) with rfl|rfl; exact h0; exact h2)
  have he {p : ℕ} (hp : p.Prime) (h3 : p%4=3) (ha : p∣x+1) (hb : p∣y+1) :
      p%8=7 := by
    by_contra hn'
    have hg : p∣y-x := by rw [show y-x=y+1-(x+1) by omega]; exact Nat.dvd_sub hb ha
    have hu := inertGap97 hxy hw hp (by omega) hg
    apply hp.not_dvd_one
    rcases (show i=0 ∨ i=2 by omega) with rfl|rfl
    · exact (Nat.dvd_add_right hu).mp ha
    exact (Nat.dvd_add_right ha).mp hu
  have ht : reducedStep96 x y m∣m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have ho' : ¬2∣reducedStep96 x y m := by
    intro hm'
    have := hm'.trans ht
    omega
  by_cases hr1 : reducedStep96 x y m%4=1
  · obtain ⟨p,hp,h3,hb,hlt,hv⟩ := oddFactor (a:=y+1) (b:=x+1) (by omega) (by omega) (by omega)
    have ha := (hs 1 (by decide) p hp).mpr hb
    rw [mul_comm] at hv
    exact ⟨p,hp,he hp h3 ha hb,ha,hb,hv,Or.inl ⟨hr1,hlt⟩⟩
  obtain ⟨p,hp,h3,ha,hlt,hv⟩ := oddFactor (a:=x+1) (b:=y+1) (by omega) (by omega) (by omega)
  have hb := (hs 1 (by decide) p hp).mp ha
  exact ⟨p,hp,he hp h3 ha hb,ha,hb,hv,Or.inr ⟨by omega,hlt⟩⟩

end Stage97
