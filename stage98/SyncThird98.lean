import SyncRecover98

/-! Any partition of the upper prime support into three parts suffices.
    Assign exponents in one part at a time. At least one of the three
    assignments reconstructs the whole lower start, at every height. -/
namespace Stage98
open Stage95 Stage97
set_option maxHeartbeats 1500000

/-- Only powers of primes of color j enter these three moduli. -/
def slice98 (y : ℕ) (color : ℕ → ℕ) (j : ℕ) (e : ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  ∏ p ∈ (y+i).primeFactors, if color p = j then p^(e i p) else 1

private theorem slotSplit {b A : ℕ} (ha : 0<A) (hb : 0<b)
    (hs : ∀ p : ℕ, p.Prime → p∣A → p∣b) :
    (∏ p ∈ b.primeFactors, p^A.factorization p)=A := by
  have hsub : A.primeFactors ⊆ b.primeFactors := by
    intro p hp
    have hh := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨hh,hs p hh (Nat.dvd_of_mem_primeFactors hp),hb.ne'⟩
  have he : (∏ p ∈ A.primeFactors, p^A.factorization p)=A :=
    Nat.factorization_prod_pow_eq_self ha.ne'
  refine Eq.trans (Finset.prod_subset hsub ?_).symm he
  intro p hp hn
  have hd : ¬ p∣A :=
    fun d => hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,ha.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]

private theorem choose {x y F : ℕ} {S : ℕ → ℕ → ℕ}
    (hs : ∀ i : ℕ, i≤2 → base98 F (x+i) (y+i) = S 0 i*S 1 i*S 2 i) :
    ∃ j : ℕ, j≤2 ∧ ∃ h : ℕ → ℕ, pieces98 x y F (S j) h ∧ size98 h ≤ size98 (S j)^2 := by
  have bound {a b c : ℕ → ℕ} (ha : size98 a≤size98 c) (hb : size98 b≤size98 c) :
      size98 (fun i => a i*b i) ≤ size98 c^2 := by
    rw [pow_two]
    convert Nat.mul_le_mul ha hb using 1
    unfold size98
    ring
  by_cases h : size98 (S 1) ≤ size98 (S 0) ∧ size98 (S 2) ≤ size98 (S 0)
  · refine ⟨0,by decide,_,?_,bound h.1 h.2⟩
    intro i hi
    rw [hs i hi,mul_assoc]
  by_cases h' : size98 (S 0) ≤ size98 (S 1) ∧ size98 (S 2) ≤ size98 (S 1)
  · refine ⟨1,by decide,_,?_,bound h'.1 h'.2⟩
    intro i hi
    rw [hs i hi]
    ring
  refine ⟨2,by decide,_,?_,bound (a:=S 0) (b:=S 1) (by omega) (by omega)⟩
  intro i hi
  rw [hs i hi,mul_comm _ (S 2 i)]

theorem thirds98 {x y F u : ℕ} (hx : 0<x) (hxy : x<y) (hu : y-x=F*u)
    (hf : 2∣F)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣x+i → p∣y+i)
    (color : ℕ → ℕ) (hc : ∀ p : ℕ, color p ≤ 2) :
    ∃ j : ℕ, j≤2 ∧ ∃ e : ℕ → ℕ → ℕ,
      (∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → e i p ≤ Nat.log p (top97 F (y+i)-1)) ∧
      rows98 y F u (slice98 y color j e) ∧
      x < F * size98 (slice98 y color j e) ∧
      ∀ v : ℕ, rows98 y F v (slice98 y color j e) →
        x = (y - F*(v % size98 (slice98 y color j e))) % (F*size98 (slice98 y color j e)) := by
  let A (i : ℕ) := base98 F (x+i) (y+i)
  let e (i p : ℕ) := (A i).factorization p
  let S (j : ℕ) := slice98 y color j e
  have hA (i : ℕ) : F.gcd (y+i)*A i=x+i ∧ 0<A i ∧ A i < top97 F (y+i) := by
    obtain ⟨he,_⟩ := syncBase98 (by omega : 0<x+i) (by omega : x+i<y+i)
      (by omega : y+i-(x+i)=F*u)
    change F.gcd (y+i)*A i=x+i at he
    refine ⟨he,Nat.pos_of_mul_pos_left (show 0<F.gcd (y+i)*A i by omega),?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a:=F.gcd (y+i))
    rw [he,top97,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    omega
  have hS (i : ℕ) (hi : i≤2) : A i=S 0 i*S 1 i*S 2 i := by
    have hprod := slotSplit (hA i).2.1 (show 0<y+i by omega)
      (fun p hp hd => hs i hi p hp (hd.trans (dvd_mul_left _ _ |>.trans
        (dvd_of_eq (hA i).1))))
    unfold S slice98
    rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    refine Eq.trans hprod.symm (Finset.prod_congr rfl ?_)
    intro p _
    have := hc p
    rcases (show color p=0 ∨ color p=1 ∨ color p=2 by omega) with h|h|h <;> simp [h,e]
  obtain ⟨j,hj,h,hh,hl⟩ := choose (x:=x) (y:=y) (F:=F) (S:=S) hS
  have hpos : 0<F := Nat.pos_of_mul_pos_right (show 0<F*u by omega)
  have hcap : weight98 y F*size98 h ≤ F^3*size98 (S j)^2 := by
    apply shortCap98 hpos
    rw [mul_pow]
    exact Nat.mul_le_mul (by have := Nat.le_of_dvd hpos hf; nlinarith) hl
  refine ⟨j,hj,e,?_,(pieceData98 hx hxy hu hh).1,pieceBound98 hx hxy hu hh hcap,
    fun v hv => reconstruct98 hx hxy hu hf hh hcap hv⟩
  intro i _ p hp
  have hpos' := (hA i).2.1
  have hdiv : p^(e i p) ∣ A i :=
    (hp.pow_dvd_iff_le_factorization hpos'.ne').mpr le_rfl
  have := Nat.le_of_dvd hpos' hdiv
  have := (hA i).2.2
  exact Nat.le_log_of_pow_le hp.one_lt (by omega)

end Stage98
