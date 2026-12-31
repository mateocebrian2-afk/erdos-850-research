import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
namespace Stage63
set_option maxHeartbeats 0

def radical63 (m : Nat) : Nat := ∏ p ∈ m.primeFactors, p

/-- Natural-number specialization of the exponent-two abc bound. -/
def AbcBudget63 (K : Nat) : Prop :=
  ∀ a b c : Nat, 0<a → 0<b → a.Coprime b → a+b=c →
    c≤K*(radical63 (a*b*c))^2

-- The definitions match the archived published AbcInequalityRationals.Statement.
def tower63 : Nat → Nat → Nat
  | 0,x => x
  | h+1,x => 2^tower63 h x
theorem towerSucc63 (h x : Nat) : tower63 (h+1) x=2^tower63 h x := rfl
def naturalInequalityAt63 (ε K : ℝ) : Prop :=
  ∀ a b c : Nat, 0<a → 0<b → a.Coprime b → a+b=c →
    (c:ℝ)≤K*(radical63 (a*b*c):ℝ)^(1+ε)
def PublishedAbc63 : Prop :=
  ∀ n : Nat, naturalInequalityAt63 (1/(n+1)) (tower63 3 (12*n+90):Nat)

theorem abcZero63 (h : PublishedAbc63) : AbcBudget63 (tower63 3 90) := by
  intro a b c ha hb hab hc
  have H := h 0 a b c ha hb hab hc
  have he' : (1:ℝ)+1/(((0:Nat):ℝ)+1)=2 := by norm_num
  have h90 : 12*0+90=90 := by decide
  change (c:ℝ)≤(tower63 3 (12*0+90):Nat)*(radical63 (a*b*c):ℝ)^(1+1/(((0:Nat):ℝ)+1)) at H
  rw [he',h90,Real.rpow_two] at H
  exact_mod_cast H

theorem radRight63 (p q c d t u : Nat) (hp : 0<p) (hq : 0<q) :
    radical63 (2^c*p^d*1*(3^t*q^u))≤6*p*q := by
  have htarget : 0<6*p*q := by positivity
  have hsub : (2^c*p^d*1*(3^t*q^u)).primeFactors ⊆ (6*p*q).primeFactors := by
    intro l hl
    obtain ⟨hlp,hdiv,_⟩ := Nat.mem_primeFactors.mp hl
    refine Nat.mem_primeFactors.mpr ⟨hlp,?_,htarget.ne'⟩
    rw [mul_one] at hdiv
    rcases (hlp.dvd_mul.mp hdiv) with h|h
    · rcases hlp.dvd_mul.mp h with h|h
      · have h' := hlp.dvd_of_dvd_pow h
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h'.trans (by decide : 2∣6)) p) q
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hlp.dvd_of_dvd_pow h) 6) q
    · rcases hlp.dvd_mul.mp h with h|h
      · have h' := hlp.dvd_of_dvd_pow h
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h'.trans (by decide : 3∣6)) p) q
      · exact dvd_mul_of_dvd_right (hlp.dvd_of_dvd_pow h) (6*p)
  unfold radical63
  exact Nat.le_of_dvd htarget ((Finset.prod_dvd_prod_of_subset _ _ (fun l => l) hsub).trans
    (Nat.prod_primeFactors_dvd _))

/-- The right equation alone yields a much sharper parameter budget than
    using an ambient upper bound for the integers of Erdős #850. -/
theorem rightBudget63 (p q c d t u K : Nat)
    (hp : 0<p) (hq : 0<q) (hu : 2≤u)
    (hy : 2^c*p^d+1=3^t*q^u) (h : AbcBudget63 K) :
    3^t*q^(u-2)≤36*K*p^2 := by
  have H := h (2^c*p^d) 1 (3^t*q^u) (by positivity) (by decide)
    (Nat.coprime_one_right _) hy
  have hrad := radRight63 p q c d t u hp hq
  have hh := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hrad 2)
  have heq : K*(6*p*q)^2=(36*K*p^2)*q^2 := by ring
  rw [heq] at hh
  have H' := H.trans hh
  have H'' : (3^t*q^(u-2))*q^2≤(36*K*p^2)*q^2 := by
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel hu]
    exact H'
  exact Nat.le_of_mul_le_mul_right H'' (by positivity)

theorem pBudget63 (p q b c d t u K : Nat)
    (hp : 0<p) (hb : 6≤b) (hq : p^b<q) (hu : 3≤u)
    (hy : 2^c*p^d+1=3^t*q^u) (h : AbcBudget63 K) :
    3^t*p^(b*(u-2)-2)<36*K := by
  have hh := rightBudget63 p q c d t u K hp (by omega) (by omega) hy h
  have hpow := Nat.pow_lt_pow_left hq (show u-2≠0 by omega)
  rw [←pow_mul] at hpow
  have hlt := (Nat.mul_lt_mul_of_pos_left hpow (show 0<3^t by positivity)).trans_le hh
  have hm : 2≤b*(u-2) := by
    have H := Nat.le_mul_of_pos_right b (show 0<u-2 by omega)
    omega
  have H : (3^t*p^(b*(u-2)-2))*p^2<(36*K)*p^2 := by
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel hm]
    exact hlt
  exact Nat.lt_of_mul_lt_mul_right H

/-- Half-shift divisibility from the original algebraic reduction improves
    the radical budget by a factor p^(2b). -/
theorem halfBudget63 (p q b c d t u K : Nat)
    (hp : 0<p) (hb : 6≤b) (hq : p^b<q) (hu : 3≤u) (htu : u≤t)
    (hy : 2^c*p^d+1=3^t*q^u) (hhalf : p^(2*b)≤3^(t-u))
    (h : AbcBudget63 K) :
    3^u*p^(b*u-2)<36*K := by
  have h0 := pBudget63 p q b c d t u K hp hb hq hu hy h
  have h1 := Nat.mul_le_mul_left (3^u) hhalf
  rw [←pow_add, Nat.add_sub_of_le htu] at h1
  have h2 := Nat.mul_le_mul_right (p^(b*(u-2)-2)) h1
  have hm : 2≤b*(u-2) := by
    have H := Nat.le_mul_of_pos_right b (show 0<u-2 by omega)
    omega
  have heq : 2*b+(b*(u-2)-2)=b*u-2 := by
    have H : b*(u-2)+b*2=b*u := by rw [←Nat.mul_add,Nat.sub_add_cancel (by omega : 2≤u)]
    omega
  rw [mul_assoc,←pow_add,heq] at h2
  exact h2.trans_lt h0

/-- Any solution forces a very large exponent-two abc constant, even for
    u=3 and without using an upper p bound. -/
theorem noModestBudget63 (p q b c d t u K : Nat)
    (hp : 100000000<p) (hb : 6≤b) (hq : p^b<q) (hu : 3≤u) (htu : u≤t)
    (hy : 2^c*p^d+1=3^t*q^u) (hhalf : p^(2*b)≤3^(t-u))
    (h : AbcBudget63 K) :
    27*(100000000:Nat)^16<36*K := by
  have H := halfBudget63 p q b c d t u K (by omega) hb hq hu htu hy hhalf h
  have hbu : 18≤b*u := (by decide : 18≤6*3).trans (Nat.mul_le_mul hb hu)
  have h1 : (100000000:Nat)^16≤p^(b*u-2) :=
    (Nat.pow_le_pow_left hp.le _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (27:Nat)≤3^u := by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) hu
  exact (Nat.mul_le_mul h2 h1).trans_lt H

/-- Uniform joint exponent cap for every K=2^A. No tower is evaluated. -/
theorem powerBudget63 (p q b c d t u A : Nat)
    (hp : 100000000<p) (hb : 6≤b) (hq : p^b<q) (hu : 3≤u) (htu : 2*u<t)
    (hy : 2^c*p^d+1=3^t*q^u) (hhalf : p^(2*b)≤3^(t-u))
    (h : AbcBudget63 (2^A)) :
    t+26*b*(u-2)<A+58 ∧ 157*u<A+58 := by
  have H0 := pBudget63 p q b c d t u (2^A) (by omega) hb hq hu hy h
  have H1 := halfBudget63 p q b c d t u (2^A) (by omega) hb hq hu (by omega) hy hhalf h
  have hp26 : 2^26≤p := by norm_num; omega
  have upper : 36*2^A≤2^(A+6) := by
    rw [pow_add]
    have H : 36≤(2:Nat)^6 := by decide
    calc _ ≤ 2^6*2^A := Nat.mul_le_mul_right _ H
      _ = _ := by ring
  have h3 (n : Nat) : 2^n≤3^n := Nat.pow_le_pow_left (by decide) _
  have hP (n : Nat) : 2^(26*n)≤p^n := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hp26 _
  have hB (n m : Nat) (H : 3^n*p^m<36*2^A) : n+26*m<A+6 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    exact ((Nat.mul_le_mul (h3 n) (hP m)).trans_lt H).trans_le upper
  have h0 := hB t (b*(u-2)-2) H0
  have h1 := hB u (b*u-2) H1
  have hm : 2≤b*(u-2) := by
    have H := Nat.le_mul_of_pos_right b (show 0<u-2 by omega)
    omega
  have hbU : 6*u≤b*u := Nat.mul_le_mul_right u hb
  have hbu : 2≤b*u := by omega
  rw [Nat.mul_assoc]
  constructor <;> omega

theorem publishedUniform63 (p q b c d t u : Nat)
    (hp : 100000000<p) (hb : 6≤b) (hq : p^b<q) (hu : 3≤u) (htu : 2*u<t)
    (hy : 2^c*p^d+1=3^t*q^u) (hhalf : p^(2*b)≤3^(t-u))
    (h : PublishedAbc63) :
    t+26*b*(u-2)<tower63 2 90+58 ∧ 157*u<tower63 2 90+58 := by
  have H := abcZero63 h
  have hK := towerSucc63 2 90
  rw [hK] at H
  exact powerBudget63 p q b c d t u (tower63 2 90) hp hb hq hu htu hy hhalf H

#print axioms Stage63.abcZero63
#print axioms Stage63.radRight63
#print axioms Stage63.halfBudget63
#print axioms Stage63.noModestBudget63
#print axioms Stage63.publishedUniform63
end Stage63
