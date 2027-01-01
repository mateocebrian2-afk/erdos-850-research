import Cubic92
import Center92

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

private theorem factor92 {X Y : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (hu : Y ≤ 2^84) (H : ∀ p : ℕ, p.Prime → 13*Y.factorization p ≤ 72*X.factorization p) :
    upperPart90 X Y ≤ 288 ∧
    ∀ p : ℕ, p.Prime → 83*X.factorization p < 15*Y.factorization p →
      upperPart90 X Y ≤ 128 := by
  let e := upperPart90 X Y
  have he : 0 < e := Nat.pos_of_dvd_of_pos (upperDvd91 X Y) hy
  have val (p : ℕ) : e.factorization p = Y.factorization p - 5*X.factorization p := by
    unfold e upperPart90
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hy.ne' (by positivity),Nat.factorization_pow]
    simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
    omega
  have hd : e^72 ∣ Y^7 := by
    apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
    rw [Nat.factorization_pow, Nat.factorization_pow]
    intro p
    simp only [Finsupp.smul_apply,smul_eq_mul,val]
    by_cases hp : p.Prime
    · have h := H p hp
      omega
    rw [Nat.factorization_eq_zero_of_not_prime Y hp]
    simp
  have hsmall : e ≤ 288 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 72 ≠ 0)).mp
    exact (Nat.le_of_dvd (by positivity) hd).trans
      ((Nat.pow_le_pow_left hu 7).trans (by decide +kernel))
  refine ⟨hsmall,?_⟩
  intro p hp h
  have h1 := H p hp
  have h2 : p^Y.factorization p ≤ 2^84 := (Nat.le_of_dvd hy
    ((hp.pow_dvd_iff_le_factorization hy.ne').mpr le_rfl)).trans hu
  have h3 := (Nat.pow_le_pow_left hp.two_le (Y.factorization p)).trans h2
  have h4 : Y.factorization p ≤ 84 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h3
  have h5 : Y.factorization p = 72 ∧ X.factorization p = 13 := by
    have h₀ : 13 ≤ X.factorization p := by linarith only [Nat.succ_le_of_lt h, h1]
    have hh : X.factorization p = 13 ∨ X.factorization p = 14 ∨ X.factorization p = 15 := by omega
    rcases hh with hh|hh|hh <;> omega
  have h6 : p=2 := by
    by_contra hn
    have hh := hp.two_le
    rw [h5.1] at h2
    exact (by decide : ¬ (3:ℕ)^72 ≤ 2^84)
      ((Nat.pow_le_pow_left (by omega : 3≤p) 72).trans h2)
  subst p
  have h7 : e.factorization 2 = 7 := by rw [val,h5.1,h5.2]
  have h8 : 128 ∣ e := (Nat.prime_two.pow_dvd_iff_le_factorization he.ne').mpr
    (by omega : 7 ≤ e.factorization 2)
  have h9 : ¬ 256 ∣ e := fun d =>
    (by omega : ¬ 8 ≤ e.factorization 2) ((Nat.prime_two.pow_dvd_iff_le_factorization he.ne').mp d)
  change e ≤ 128
  omega

private theorem above83 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hy : 2^81 ≤ y+1) (hg : (y+1)*(x+1).gcd (y+1) < 45441000*(excess90 x y)^3)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      83*(x+i).factorization p < 15*(y+i).factorization p := by
  by_contra hn
  have H (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) :
      15*(y+i).factorization p ≤ 83*(x+i).factorization p := by
    by_contra! h
    have d := Nat.dvd_of_factorization_pos (show (y+i).factorization p ≠ 0 by omega)
    exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr d,h⟩
  have hc : (y+1)^26 < 45441000^83 :=
    center92 (a:=83) (b:=15) hx hxy hg (by decide) (by decide) (by decide) H
  have ht : y+1 < 2^82 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 26 ≠ 0)).mp
    exact hc.trans_le (by decide +kernel)
  have H' (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) :
      17*(y+i).factorization p ≤ 94*(x+i).factorization p := by
    by_contra! h
    have h' : 83 ≤ (y+i).factorization p := by
      linarith only [Nat.succ_le_of_lt h, H i hi p hp]
    have hu := (Nat.pow_le_pow_left hp.two_le 83).trans
      (Nat.le_of_dvd (by omega : 0 < y+i)
        ((hp.pow_dvd_iff_le_factorization (by omega : y+i ≠ 0)).mpr h'))
    omega
  have hd : (y+1)^30 < 45441000^94 :=
    center92 (a:=94) (b:=17) hx hxy hg (by decide) (by decide) (by decide) H'
  exact (by decide +kernel : ¬ ((2:ℕ)^81)^30 < 45441000^94)
    ((Nat.pow_le_pow_left hy 30).trans_lt hd)

/-- A strict increase beyond 72/13 at the cube, with no bound on
    the number of primes and only a lower threshold on the upper center. -/
theorem jump92 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : (x+1)^3 ≤ y+1)
    (ht : 2^81 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      72*(x+i).factorization p < 13*(y+i).factorization p := by
  by_contra hn
  have H (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) :
      13*(y+i).factorization p ≤ 72*(x+i).factorization p := by
    by_contra! h
    have d := Nat.dvd_of_factorization_pos (show (y+i).factorization p ≠ 0 by omega)
    exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr d,h⟩
  have h2 : 2 ∣ y → 2 ∣ x := (hs 0 (by decide) 2 Nat.prime_two).mpr
  have hg := cubic92 hx hxy hy h2
  have hc : (y+1)^22 < 45441000^72 :=
    center92 (a:=72) (b:=13) hx hxy hg (by decide) (by decide) (by decide) H
  have hu : y+1 < 2^84 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 22 ≠ 0)).mp
    exact hc.trans_le (by decide +kernel)
  have hj : 25000 ≤ (x+1).gcd (y+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 72 ≠ 0)).mp
    exact (show (25000:ℕ)^72 ≤ (2^81)^13 by decide +kernel).trans
      ((Nat.pow_le_pow_left ht 13).trans (Nat.le_of_dvd
        (pow_pos (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos x)) _)
        (centerDvd92 (Nat.succ_pos x) (Nat.succ_pos y) (by decide) (H 1 (by decide)))))
  have f (i : ℕ) (hi : i ≤ 2) := factor92 (by omega : 0 < x+i)
    (by omega : 0 < y+i) (by omega) (H i hi)
  obtain ⟨i,p,hi,hp,_,h⟩ := above83 hx hxy ht hg hs
  have hu' := (f i hi).2 p hp h
  have hE : excess90 x y ≤ 128*288*288 := by
    rw [excessProduct91 h2]
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact Nat.mul_le_mul (Nat.mul_le_mul hu' (f 1 (by decide)).1) (f 2 (by decide)).1
    · rw [show (128:ℕ)*288*288=288*128*288 by decide]
      exact Nat.mul_le_mul (Nat.mul_le_mul (f 0 (by decide)).1 hu') (f 2 (by decide)).1
    · rw [show (128:ℕ)*288*288=288*288*128 by decide]
      exact Nat.mul_le_mul (Nat.mul_le_mul (f 0 (by decide)).1 (f 1 (by decide)).1) hu'
  exact (by decide +kernel : ¬ (2:ℕ)^81*25000 < 45441000*(128*288*288)^3)
    ((Nat.mul_le_mul ht hj).trans_lt (hg.trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE 3))))

end Stage92
#print axioms Stage92.jump92
