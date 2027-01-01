import Peel97

/-! A recursion on local changes and a second recursion on common gap divisors. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

/-- At each round test all powers at all moduli dividing the reduced step.
The companion must have a different prime base, not just another exponent. -/
def survives97 (F b : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, p, k => start97 F b p k
  | t+1, p, k => survives97 F b t p k ∧
    ∀ l e : ℕ, l∣step97 F b → ¬p^(k*e) ≡ 1 [MOD l] →
      ∃ r j : ℕ, r≠p ∧ survives97 F b t r j ∧ ¬r^(j*e) ≡ 1 [MOD l]

theorem survivesJump97 {a b F : ℕ} (ha : 0<a) (hab : a<b) (hf : F∣b-a)
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣b) (t : ℕ)
    (p : ℕ) (hp : p.Prime) (hj : 0<jump97 a b p) :
    survives97 F b t p (jump97 a b p) := by
  induction t generalizing p with
  | zero => exact jumpTop97 ha hab hf hp (hs p hp) hj
  | succ t ih =>
    refine ⟨ih p hp hj,?_⟩
    intro l e hl ht
    obtain ⟨r,hr,hrp,hj',hu⟩ := companion97 ha hab hf hl ht
    exact ⟨r,_,hrp,ih r hr hj',hu⟩

/-- A rise of k requires p^k dividing the reduced upper entry. -/
theorem riseMove97 {a b F p : ℕ} (ha : 0<a) (hab : a<b) (hf : F∣b-a)
    (hp : p.Prime) (hu : a.factorization p < b.factorization p) :
    p^(jump97 a b p) ∣ top97 F b := by
  obtain ⟨A,hA,hsize,he,ht⟩ := topData97 ha hab hf
  have hb := ha.trans hab
  have hg := Nat.gcd_pos_of_pos_right F hb
  have htop : 0<top97 F b := by omega
  have va : a.factorization p = (F.gcd b).factorization p + A.factorization p := by
    conv_lhs => rw [←he,Nat.factorization_mul hg.ne' hA.ne',Finsupp.add_apply]
  have vb : b.factorization p = (F.gcd b).factorization p + (top97 F b).factorization p := by
    conv_lhs => rw [←ht,Nat.factorization_mul hg.ne' htop.ne',Finsupp.add_apply]
  apply (hp.pow_dvd_iff_le_factorization htop.ne').mpr
  unfold jump97
  omega

/-- A certificate uses only a seed divisor, the upper block and local tests.
No lower entry appears in the constructors. -/
inductive Forced97 (y seed last : ℕ) : ℕ → Prop where
  | root : Forced97 y seed last seed
  | join {F H} : Forced97 y seed last F → Forced97 y seed last H → Forced97 y seed last (Nat.lcm F H)
  | lift {F i p c t : ℕ} : Forced97 y seed last F → i≤last → p.Prime → c≤(y+i).factorization p →
      (∀ k : ℕ, survives97 F (y+i) t p k → p^k∣top97 F (y+i) →
        c+k≤(y+i).factorization p) → Forced97 y seed last (p^c)

theorem forcedDvd97 {x y seed last F : ℕ} (hx : 0<x) (hxy : x<y) (hseed : seed∣y-x)
    (hs : ∀ i : ℕ, i≤last → ∀ p : ℕ, p.Prime → p∣x+i → p∣y+i)
    (cert : Forced97 y seed last F) : F∣y-x := by
  induction cert with
  | root => exact hseed
  | join _ _ ih ih' => exact Nat.lcm_dvd ih ih'
  | @lift F i p c t _ hi hp hc hall ih =>
    have ha : 0<x+i := by omega
    have hb : 0<y+i := by omega
    have hab : x+i<y+i := by omega
    have he : y+i-(x+i)=y-x := by omega
    have hf : F∣y+i-(x+i) := he.symm ▸ ih
    rw [←he]
    apply Nat.dvd_sub ((hp.pow_dvd_iff_le_factorization hb.ne').mpr hc)
    apply (hp.pow_dvd_iff_le_factorization ha.ne').mpr
    by_contra! h
    have hu : (x+i).factorization p < (y+i).factorization p := by omega
    have hj : 0<jump97 (x+i) (y+i) p := by unfold jump97; omega
    have hv := hall _ (survivesJump97 ha hab hf (hs i hi) t p hp hj)
      (riseMove97 ha hab hf hp hu)
    unfold jump97 at hv
    omega

end Stage97
