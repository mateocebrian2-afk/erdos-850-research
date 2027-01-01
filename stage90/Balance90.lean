import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.ModEq

/-!
A bounded-ratio obstruction for arbitrary triples of positive integers.
For i = 0,1,2 set Pᵢ = (x+i)(x+d+i). A bound by five on the ratios
of corresponding prime multiplicities would give Pᵢ ∣ gcd(x+i,d)^6.
We use all three sixth powers in a simultaneous local sieve.
-/
namespace Stage90
namespace Balance

set_option maxHeartbeats 1500000

private def square (a : ℕ) : Bool := a.sqrt ^ 2 == a

private def twoSquares (a b c : ℕ) : Bool :=
  (square a && square b) || (square a && square c) || (square b && square c)

private def localTest (a b c m : ℕ) : Bool :=
  let residues := (List.range m).map fun t => t^6 % m
  (List.range m).any fun x => (List.range m).any fun d =>
    let A := a * (x * (x+d))
    let B := b * ((x+1) * (x+d+1))
    let C := c * ((x+2) * (x+d+2))
    (A*B*C % m == (2*d)^6 % m) &&
      residues.contains (A % m) && residues.contains (B % m) && residues.contains (C % m)

/-- Memoize the small moduli only. Every entry is built by localTest. -/
private def table (m : ℕ) : Array (Array (Array Bool)) :=
  Array.ofFn fun a : Fin m => Array.ofFn fun b : Fin m =>
    Array.ofFn fun c : Fin m => localTest a.val b.val c.val m

private def smallTables : List (ℕ × Array (Array (Array Bool))) :=
  [7,9,13,16].map (fun m => (m, table m))

private def cache (a b c : ℕ) : Bool :=
  smallTables.all fun ⟨m, t⟩ =>
    (((((t[a%m]?).getD #[])[b%m]?).getD #[])[c%m]?).getD false

private def moduli : List ℕ := [19, 31, 37, 43, 27, 64, 25, 61, 73, 97, 81, 49]

private def checkTriple (a b c : ℕ) : Bool :=
  twoSquares a b c || !(cache a b c && moduli.all (fun m => localTest (a%m) (b%m) (c%m) m))

private def check : Bool :=
  (List.range 8000).all fun i =>
    (List.range (8000 / (i+1))).all fun j =>
      (List.range (8000 / ((i+1)*(j+1)))).all fun k =>
        checkTriple (i+1) (j+1) (k+1)

private theorem checked : check = true := by native_decide

private theorem certificate {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a*b*c ≤ 8000) : checkTriple a b c = true := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have hab : (i+1)*(j+1) ≤ 8000 := by nlinarith
  have ha' : i < 8000 := by nlinarith
  have hb' : j < 8000 / (i+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < i+1)).mpr
    rwa [mul_comm]
  have hc' : k < 8000 / ((i+1)*(j+1)) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (i+1)*(j+1))).mpr
    rwa [mul_comm]
  have H := checked
  unfold check at H
  simp only [List.all_eq_true, List.mem_range] at H
  exact H i ha' j hb' k hc'

private theorem isSixth {m x r u : ℕ} (hm : 0 < m) (h : x ≡ r [MOD m])
    (hu : r = u^6) :
    (((List.range m).map fun t => t^6 % m).contains (x % m)) = true := by
  subst r
  simp only [List.contains_iff_mem, List.mem_map, List.mem_range]
  exact ⟨u%m, Nat.mod_lt _ hm, (((Nat.mod_modEq u m).pow 6).trans h.symm)⟩

private theorem localPass {x d a b c u v w m : ℕ}
    (hu : a * (x * (x+d)) = u^6)
    (hv : b * ((x+1) * (x+d+1)) = v^6)
    (hw : c * ((x+2) * (x+d+2)) = w^6)
    (huvw : u*v*w = 2*d) (hm : 0 < m) : localTest (a%m) (b%m) (c%m) m = true := by
  have hx := Nat.mod_modEq x m
  have hd := Nat.mod_modEq d m
  have A := (Nat.mod_modEq a m).mul (hx.mul (hx.add hd))
  have B := (Nat.mod_modEq b m).mul ((hx.add_right 1).mul ((hx.add hd).add_right 1))
  have C := (Nat.mod_modEq c m).mul ((hx.add_right 2).mul ((hx.add hd).add_right 2))
  have H := (A.mul B).mul C
  rw [hu, hv, hw, ← mul_pow, ← mul_pow, huvw] at H
  have target := H.trans ((hd.symm.mul_left 2).pow 6)
  unfold localTest
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  exact ⟨x%m, Nat.mod_lt _ hm, d%m, Nat.mod_lt _ hm,
    ⟨⟨target, isSixth hm A hu⟩, isSixth hm B hv⟩, isSixth hm C hw⟩


private theorem squareProduct {a p u : ℕ} (ha : 0 < a) (h : a * p = u^6)
    (hs : square a = true) : ∃ t : ℕ, p = t^2 := by
  have hs' : a.sqrt^2 = a := by simpa only [square, beq_iff_eq] using hs
  have hd : a.sqrt ^ 2 ∣ (u^3)^2 := by
    rw [hs', ← pow_mul, ← h]
    exact dvd_mul_right _ _
  obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  refine ⟨t, Nat.eq_of_mul_eq_mul_left ha ?_⟩
  rw [h, show u^6 = (u^3)^2 by ring, ht, mul_pow, hs']

/-- Two distinct shifts at distance at most two cannot both give squares
when d² ≤ 5x(x+d). Their square roots would differ by strictly more
than the shift, but strictly less than the next integer. -/
private theorem notTwoSquares {x d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hk' : k ≤ 2)
    (h : d^2 ≤ 5*x*(x+d)) (h₁ : ∃ t : ℕ, x*(x+d) = t^2)
    (h₂ : ∃ t : ℕ, (x+k)*(x+d+k) = t^2) : False := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  have hlo : 2*u < 2*x+d := by
    by_contra! h'
    have hh := Nat.pow_le_pow_left h' 2
    nlinarith [show 0 < d^2 by positivity]
  have hhi : 2*x+d ≤ 3*u := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith
  have hl : u+k < v := by
    by_contra! h'
    have hh := Nat.pow_le_pow_left h' 2
    nlinarith [Nat.mul_lt_mul_of_pos_right hlo hk]
  have hv' := Nat.pow_le_pow_left (show u+k+1 ≤ v by omega) 2
  nlinarith [Nat.mul_le_mul_right k hhi, Nat.mul_le_mul_left u hk']

private theorem notTwoCoefficients {x d a b c u v w : ℕ} (hd : 0 < d)
    (h : d^2 ≤ 5*x*(x+d)) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : a * (x * (x+d)) = u^6)
    (hv : b * ((x+1) * (x+d+1)) = v^6)
    (hw : c * ((x+2) * (x+d+2)) = w^6)
    (hs : twoSquares a b c = true) : False := by
  simp only [twoSquares, Bool.or_eq_true, Bool.and_eq_true] at hs
  rcases hs with ((⟨ha', hb'⟩ | ⟨ha', hc'⟩) | ⟨hb', hc'⟩)
  · exact notTwoSquares hd (by decide : 0 < 1) (by decide) h
      (squareProduct ha hu ha') (squareProduct hb hv hb')
  · exact notTwoSquares hd (by decide : 0 < 2) (by decide) h
      (squareProduct ha hu ha') (squareProduct hc hw hc')
  · have H : d^2 ≤ 5*(x+1)*(x+1+d) := by nlinarith
    apply notTwoSquares hd (by decide : 0 < 1) (by decide) H
    · rw [show x+1+d = x+d+1 by omega]
      exact squareProduct hb hv hb'
    · rw [show x+1+d+1 = x+d+2 by omega]
      exact squareProduct hc hw hc'

/-- The factorisation of 2d is arbitrary. No support assumption is needed. -/
theorem sixPowerObstruction {x d u v w : ℕ} (hx : 0 < x) (hd : 0 < d)
    (h : d^2 ≤ 5*x*(x+d)) (huvw : u*v*w = 2*d)
    (hu : x * (x+d) ∣ u^6)
    (hv : (x+1) * (x+d+1) ∣ v^6)
    (hw : (x+2) * (x+d+2) ∣ w^6) : False := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  obtain ⟨c, hc⟩ := hw
  rw [mul_comm] at ha hb hc
  have he : a*b*c * ((x * (x+d)) * ((x+1) * (x+d+1)) * ((x+2) * (x+d+2))) =
      (2*d)^6 := by
    rw [← huvw, mul_pow, mul_pow, ha, hb, hc]
    ring
  have ha' : 0 < a := by
    by_contra! h'
    simp [show a=0 by omega] at he
    exact (show 0 < (2*d)^6 by positivity).ne he
  have hb' : 0 < b := by
    by_contra! h'
    simp [show b=0 by omega] at he
    exact (show 0 < (2*d)^6 by positivity).ne he
  have hc' : 0 < c := by
    by_contra! h'
    simp [show c=0 by omega] at he
    exact (show 0 < (2*d)^6 by positivity).ne he
  have bound : a*b*c ≤ 8000 := by
    have H := Nat.pow_le_pow_left h 3
    apply le_of_mul_le_mul_right _ (show 0 < (x*(x+d))^3 by positivity)
    calc
      _ ≤ a*b*c * ((x * (x+d)) * ((x+1) * (x+d+1)) * ((x+2) * (x+d+2))) := by
        rw [pow_succ, sq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
          (Nat.mul_le_mul (by omega) (by omega)))
      _ = (2*d)^6 := he
      _ ≤ _ := by linarith only [H]
  have cert := certificate ha' hb' hc' bound
  have hall : moduli.all (fun m => localTest (a%m) (b%m) (c%m) m) = true := by
    apply List.all_eq_true.mpr
    intro m hm
    apply localPass ha.symm hb.symm hc.symm huvw
    simp [moduli] at hm
    omega
  have hcache : cache a b c = true := by
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hz
    have hm' : 0 < m := by simp at hm; omega
    simp only [table, Array.getElem?_ofFn, Nat.mod_lt _ hm', ↓reduceDIte, Option.getD_some]
    exact localPass ha.symm hb.symm hc.symm huvw hm'
  simp only [checkTriple, hall, hcache, Bool.and_true, Bool.not_true, Bool.or_false] at cert
  exact notTwoCoefficients hd h ha' hb' hc' ha.symm hb.symm hc.symm cert


private theorem allGcds {x d a b c : ℕ} (ha : a ∣ x) (hb : b ∣ x+1) (hc : c ∣ x+2)
    (ha' : a ∣ d) (hb' : b ∣ d) (hc' : c ∣ d) : a*b*c ∣ 2*d := by
  have hcop := Nat.Coprime.of_dvd ha hb
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x))
  have hl := Nat.lcm_dvd (hcop.mul_dvd_of_dvd_of_dvd ha' hb') hc'
  have hg : Nat.gcd (a*b) c ∣ 2 := by
    have H := (Nat.gcd_dvd_left (a*b) c).trans (mul_dvd_mul ha hb)
    have H' := (Nat.gcd_dvd_right (a*b) c).trans hc
    have K := dvd_add H H'
    rw [show x*(x+1)+(x+2) = x*(x+2)+2 by ring] at K
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right H' x)).mp K
  rw [← Nat.gcd_mul_lcm]
  exact mul_dvd_mul hg hl

private theorem fromBounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (H : ∀ p : ℕ, Nat.Prime p →
      a.factorization p ≤ 5*b.factorization p ∧ b.factorization p ≤ 5*a.factorization p) :
    a*b ∣ Nat.gcd a b ^ 6 := by
  have h := Nat.gcd_pos_of_pos_left b ha
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  rw [Nat.factorization_mul ha.ne' hb.ne', Nat.factorization_pow,
    Nat.factorization_gcd ha.ne' hb.ne']
  intro p
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.inf_apply, smul_eq_mul]
  by_cases hp : Nat.Prime p
  · obtain ⟨hl, hr⟩ := H p hp
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime b hp]
    decide

theorem tripleGap {x d : ℕ} (hx : 0 < x) (hd : 0 < d)
    (h : d^2 ≤ 5*x*(x+d))
    (H : ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, Nat.Prime p →
      (x+i).factorization p ≤ 5*(x+d+i).factorization p ∧
      (x+d+i).factorization p ≤ 5*(x+i).factorization p) : False := by
  let G := fun i : ℕ => Nat.gcd (x+i) (x+d+i)
  have hg : ∀ i, G i ∣ d := by
    intro i
    have H' := Nat.dvd_sub (Nat.gcd_dvd_right (x+i) (x+d+i))
      (Nat.gcd_dvd_left (x+i) (x+d+i))
    rwa [show x+d+i-(x+i) = d by omega] at H'
  obtain ⟨t, ht⟩ := allGcds (x:=x) (Nat.gcd_dvd_left x (x+d))
    (Nat.gcd_dvd_left (x+1) (x+d+1)) (Nat.gcd_dvd_left (x+2) (x+d+2))
    (hg 0) (hg 1) (hg 2)
  have hprod : (G 0 * t) * G 1 * G 2 = 2*d := by
    rw [ht]
    change G 0 * t * G 1 * G 2 = G 0 * G 1 * G 2 * t
    ring
  apply sixPowerObstruction hx hd h hprod
  · rw [mul_pow]
    exact dvd_mul_of_dvd_left (fromBounds hx (by positivity) (H 0 (by decide))) _
  · exact fromBounds (by positivity) (by positivity) (H 1 (by decide))
  · exact fromBounds (by positivity) (by positivity) (H 2 (by decide))

end Balance

/-- At every scale, for y/x ≤ (7 + 3√5) / 2 one of the three positions has
a multiplicity change by a factor strictly larger than five. For matches
the winning prime occurs in both entries, so one is a multiple of p^6. -/
theorem multiplicityFive90 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (h : (y-x)^2 ≤ 5*x*y) :
    ∃ i : ℕ, i ≤ 2 ∧ ∃ p : ℕ, Nat.Prime p ∧
      (5*(x+i).factorization p < (y+i).factorization p ∨
       5*(y+i).factorization p < (x+i).factorization p) := by
  let d := y-x
  have hd : 0 < d := Nat.sub_pos_of_lt hxy
  have hy : x+d=y := Nat.add_sub_of_le hxy.le
  apply by_contra
  intro hn
  apply Balance.tripleGap hx hd (by rwa [hy])
  intro i hi p hp
  rw [hy]
  constructor
  · by_contra! h'
    exact hn ⟨i, hi, p, hp, Or.inr h'⟩
  · by_contra! h'
    exact hn ⟨i, hi, p, hp, Or.inl h'⟩

end Stage90

#print axioms Stage90.multiplicityFive90


