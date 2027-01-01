import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic

/- A fourth-power test on two positions at slope 10/3. -/
namespace Stage94
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def posTerms (a b h : ℤ) : ℤ :=
  ((((5*(a^14*b^0)*h^0 +
  2457*(a^10*b^2)*h^2) +
  (5460*(a^9*b^2)*h^3 +
  85995*(a^4*b^5)*h^5)) +
  ((47320*(a^4*b^4)*h^6 +
  92820*(a^3*b^5)*h^6) +
  (94640*(a^3*b^4)*h^7 +
  16380*(a^2*b^5)*h^7))) +
  (((29120*(a^2*b^4)*h^8 +
  34020*(a^1*b^6)*h^7) +
  (38640*(a^1*b^5)*h^8 +
  17920*(a^1*b^4)*h^9)) +
  ((6615*(a^0*b^7)*h^7 +
  19004*(a^0*b^6)*h^8) +
  (19296*(a^0*b^5)*h^9 +
  6912*(a^0*b^4)*h^10))))

private def negTerms (a b h : ℤ) : ℤ :=
  (((455*(a^12*b^1)*h^1 +
  (1820*(a^11*b^1)*h^2 +
  2548*(a^10*b^1)*h^3)) +
  (20475*(a^8*b^3)*h^3 +
  (5460*(a^8*b^2)*h^4 +
  20280*(a^7*b^3)*h^4))) +
  ((3120*(a^7*b^2)*h^5 +
  (39585*(a^6*b^4)*h^4 +
  54600*(a^6*b^3)*h^5)) +
  ((32760*(a^5*b^4)*h^5 +
  77168*(a^5*b^3)*h^6) +
  (43680*(a^4*b^3)*h^7 +
  12285*(a^2*b^6)*h^6))))

private def topTerms (a b h : ℤ) : ℤ :=
  -70*a^13*b - 4550*a^9*b^3*h^2 + 34398*a^5*b^5*h^4 + 13230*a*b^7*h^6

private def form (a b h : ℤ) : ℤ := topTerms a b h + posTerms a b h - negTerms a b h

private theorem flip (a b h : ℤ) : form (a+h) (b+h) (-h) = form a b h := by
  unfold form topTerms posTerms negTerms
  ring

private theorem weight {a b : ℤ} (ha : 0 < a) (hb : a^2 ≤ b)
    {i j : ℕ} (h : i+2*j ≤ 14) : a^i*b^j ≤ b^7 := by
  have hb' : 1 ≤ b := by nlinarith
  have h2 : (a^i*b^j)^2 ≤ (b^7)^2 := by
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm i 2,mul_comm j 2,pow_mul]
    calc
      _ ≤ b^i*b^(2*j) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ hb' h
  nlinarith [show 0 ≤ b^7 by positivity]

private theorem mon {a b h : ℤ} (ha : 0 < a) (hb : a^2 ≤ b) (hh : h=1 ∨ h=2)
    (i j k : ℕ) (c : ℤ) (hc : 0 ≤ c) (hw : i+2*j ≤ 14) :
    0 ≤ c*(a^i*b^j)*h^k ∧ c*(a^i*b^j)*h^k ≤ (c*2^k)*b^7 := by
  have hh0 : 0 ≤ h := by omega
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  refine ⟨by positivity, ?_⟩
  rw [show (c:ℤ)*2^k*b^7=c*b^7*2^k by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (weight ha hb hw) hc)
    (pow_le_pow_left₀ hh0 (by omega : h≤2) _) (by positivity) (by positivity)

private theorem join {b x y m n : ℤ} (u : 0 ≤ x ∧ x ≤ m*b^7) (v : 0 ≤ y ∧ y ≤ n*b^7) :
    0 ≤ x+y ∧ x+y ≤ (m+n)*b^7 := by
  rw [add_mul]
  exact ⟨add_nonneg u.1 v.1,add_le_add u.2 v.2⟩

private theorem posTermsBound {a b h : ℤ} (ha : 0 < a) (hb : a^2 ≤ b) (hh : h=1 ∨ h=2) :
    0 ≤ posTerms a b h ∧ posTerms a b h ≤ 79530217*b^7 := by
  have h0 := (join
      (join
      (join
      (join
      (mon ha hb hh 14 0 0 5 (by decide) (by decide)) (mon ha hb hh 10 2 2 2457 (by decide) (by decide))) (join
      (mon ha hb hh 9 2 3 5460 (by decide) (by decide)) (mon ha hb hh 4 5 5 85995 (by decide) (by decide)))) (join
      (join
      (mon ha hb hh 4 4 6 47320 (by decide) (by decide)) (mon ha hb hh 3 5 6 92820 (by decide) (by decide))) (join
      (mon ha hb hh 3 4 7 94640 (by decide) (by decide)) (mon ha hb hh 2 5 7 16380 (by decide) (by decide))))) (join
      (join
      (join
      (mon ha hb hh 2 4 8 29120 (by decide) (by decide)) (mon ha hb hh 1 6 7 34020 (by decide) (by decide))) (join
      (mon ha hb hh 1 5 8 38640 (by decide) (by decide)) (mon ha hb hh 1 4 9 17920 (by decide) (by decide)))) (join
      (join
      (mon ha hb hh 0 7 7 6615 (by decide) (by decide)) (mon ha hb hh 0 6 8 19004 (by decide) (by decide))) (join
      (mon ha hb hh 0 5 9 19296 (by decide) (by decide)) (mon ha hb hh 0 4 10 6912 (by decide) (by decide))))))
  unfold posTerms
  exact h0

private theorem negTermsBound {a b h : ℤ} (ha : 0 < a) (hb : a^2 ≤ b) (hh : h=1 ∨ h=2) :
    0 ≤ negTerms a b h ∧ negTerms a b h ≤ 15448966*b^7 := by
  have h0 := (join
      (join
      (join
      (mon ha hb hh 12 1 1 455 (by decide) (by decide)) (join
      (mon ha hb hh 11 1 2 1820 (by decide) (by decide)) (mon ha hb hh 10 1 3 2548 (by decide) (by decide)))) (join
      (mon ha hb hh 8 3 3 20475 (by decide) (by decide)) (join
      (mon ha hb hh 8 2 4 5460 (by decide) (by decide)) (mon ha hb hh 7 3 4 20280 (by decide) (by decide))))) (join
      (join
      (mon ha hb hh 7 2 5 3120 (by decide) (by decide)) (join
      (mon ha hb hh 6 4 4 39585 (by decide) (by decide)) (mon ha hb hh 6 3 5 54600 (by decide) (by decide)))) (join
      (join
      (mon ha hb hh 5 4 5 32760 (by decide) (by decide)) (mon ha hb hh 5 3 6 77168 (by decide) (by decide))) (join
      (mon ha hb hh 4 3 7 43680 (by decide) (by decide)) (mon ha hb hh 2 6 6 12285 (by decide) (by decide))))))
  unfold negTerms
  exact h0

private theorem topBound {a b h : ℤ} (ha : 0 < a) (hb : a^2 ≤ b) (hh : h=1 ∨ h=2) :
    8610*a*b^7 ≤ topTerms a b h ∧ topTerms a b h ≤ 1397088*a*b^7 := by
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have p := mul_le_mul_of_nonneg_left (weight ha hb (i:=12) (j:=1) (by decide)) ha.le
  have q := mul_le_mul_of_nonneg_left (weight ha hb (i:=8) (j:=3) (by decide)) ha.le
  have r := mul_le_mul_of_nonneg_left (weight ha hb (i:=4) (j:=5) (by decide)) ha.le
  have u : 0 ≤ a^13*b := by positivity
  have v : 0 ≤ a^9*b^3 := by positivity
  have w : 0 ≤ a^5*b^5 := by positivity
  have t : 0 ≤ a*b^7 := by positivity
  unfold topTerms
  rcases hh with rfl|rfl <;> constructor <;> linarith only [p,q,r,u,v,w,t]

private theorem bounds {a b h : ℤ} (ha : 2^25 ≤ a) (hb : a^2 ≤ b) (hh : h=1 ∨ h=2) :
    0 < form a b h ∧ h^4*form a b h < b^8 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hp := posTermsBound ha0 hb hh
  have hn := negTermsBound ha0 hb hh
  have ht := topBound ha0 hb hh
  have hsmall : 15448966 < 8610*a := by omega
  have hlarge : 16*(1397088*a+79530217) < b := by nlinarith only [ha,hb]
  have h1 := mul_lt_mul_of_pos_right hsmall (show 0<b^7 by positivity)
  have h2 := mul_lt_mul_of_pos_right hlarge (show 0<b^7 by positivity)
  have h3 : 0 < form a b h := by
    unfold form
    linarith only [h1,hp.1,hn.2,ht.1]
  refine ⟨h3,?_⟩
  have h4 : h^4 ≤ 16 := by rcases hh with rfl|rfl <;> decide
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h4 h3.le)
  unfold form
  linarith only [h2,hp.2,hn.1,ht.2]

private theorem localHighZ {a b : ℤ} (h : ℤ)
    (d1 : b ∣ a^4) (d2 : b^2 ∣ a^7) (d3 : b^3 ∣ a^10) (d4 : b^4 ∣ a^14) :
    b^4 ∣ form a b h := by
  let A := -7*(10*a^3 + 65*a^2*h + 260*a*h^2 + 364*h^3)
  let B := 39*h^2*(63*a^3 + 140*a^2*h - 140*a*h^2 - 80*h^3)
  let C := -13*h^2*(350*a^5 + 1575*a^4*h + 1560*a^3*h^2 + 4200*a^2*h^3 +
    5936*a*h^4 + 3360*h^5)
  let D := -h^4*(39585*a^6 - 34398*a^5*b + 32760*a^5*h - 85995*a^4*b*h -
    47320*a^4*h^2 - 92820*a^3*b*h^2 - 94640*a^3*h^3 + 12285*a^2*b^2*h^2 -
    16380*a^2*b*h^3 - 29120*a^2*h^4 - 13230*a*b^3*h^2 - 34020*a*b^2*h^3 -
    38640*a*b*h^4 - 17920*a*h^5 - 6615*b^3*h^3 - 19004*b^2*h^4 -
    19296*b*h^5 - 6912*h^6)
  have f : form a b h = a^14*5 + a^10*b*A + a^7*b^2*B + a^4*b^3*C + b^4*D := by
    unfold form topTerms posTerms negTerms A B C D
    ring
  obtain ⟨k1,h1⟩ := d1
  obtain ⟨k2,h2⟩ := d2
  obtain ⟨k3,h3⟩ := d3
  obtain ⟨k4,h4⟩ := d4
  refine ⟨k4*5+k3*A+k2*B+k1*C+D, ?_⟩
  rw [f,h4,h3,h2,h1]
  ring

private theorem localHigh {a b : ℕ} (h : ℤ) (d : b^3 ∣ a^10) :
    (b:ℤ)^4 ∣ form a b h := by
  have lift (n m : ℕ) (H : 10*n ≤ m*3) : b^n ∣ a^m := by
    apply (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    rw [←pow_mul,←pow_mul, Nat.mul_comm n 3, pow_mul]
    exact (pow_dvd_pow_of_dvd d n).trans (by rw [←pow_mul]; exact pow_dvd_pow a H)
  exact localHighZ h (by exact_mod_cast (show b ∣ a^4 by simpa using lift 1 4 (by decide)))
    (by exact_mod_cast lift 2 7 (by decide)) (by exact_mod_cast d)
    (by exact_mod_cast lift 4 14 (by decide))

/-- The two cubic divisibilities at slope 10/3 are incompatible at or above
    the square. No information is required about the third position. -/
theorem pairHigh94 {a b h : ℕ} (ha : 2^25 ≤ a) (hb : a^2 ≤ b) (hh : h=1 ∨ h=2)
    (d0 : b^3 ∣ a^10) (d1 : (b+h)^3 ∣ (a+h)^10) : False := by
  have t0 := localHigh h d0
  have t1 := localHigh (-(h:ℤ)) d1
  push_cast at t1
  rw [flip] at t1
  have d : Nat.gcd b (b+h) ∣ h :=
    (Nat.dvd_add_right (Nat.gcd_dvd_left b (b+h))).mp (Nat.gcd_dvd_right b (b+h))
  have g : Nat.gcd (b^4) ((b+h)^4) ∣ h^4 := by
    rw [Nat.pow_gcd_pow]
    exact pow_dvd_pow_of_dvd d 4
  let f := form a b h
  have u : b^4 ∣ f.natAbs := by simpa [f] using Int.natAbs_dvd_natAbs.mpr t0
  have v : (b+h)^4 ∣ f.natAbs := by
    have d : (((b+h:ℕ):ℤ))^4 ∣ f := by push_cast; exact t1
    simpa using Int.natAbs_dvd_natAbs.mpr d
  have w : b^4*(b+h)^4 ∣ h^4*f.natAbs := by
    rw [← Nat.gcd_mul_lcm]
    exact mul_dvd_mul g (Nat.lcm_dvd u v)
  have z : ((b^4*(b+h)^4 : ℕ):ℤ) ∣ (h:ℤ)^4*f := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact w
  have hs := bounds (a:=a) (b:=b) (h:=h) (by exact_mod_cast ha)
    (by exact_mod_cast hb) (by omega)
  have hh0 : 0 < (h:ℤ) := by omega
  have hf : 0 < f := hs.1
  have hlt : ((b^4*(b+h)^4 : ℕ):ℤ) < (b:ℤ)^8 :=
    (Int.le_of_dvd (by positivity) z).trans_lt hs.2
  have hl : b^4*(b+h)^4 < b^8 := by exact_mod_cast hlt
  apply (not_lt_of_ge _ hl)
  rw [show b^8=b^4*b^4 by ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private theorem highWitness {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ p : ℕ, p.Prime → (p∣a ↔ p∣b)) (h : ¬ b^3 ∣ a^10) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 10*a.factorization p < 3*b.factorization p := by
  by_contra hn
  apply h
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  rw [Nat.factorization_pow, Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_contra! h
  have hp : p.Prime := by
    by_contra hp
    rw [Nat.factorization_eq_zero_of_not_prime b hp] at h
    omega
  exact hn ⟨p,hp,(hs p hp).mpr (Nat.dvd_of_factorization_pos (by omega)),h⟩

/-- A rise at a different position is forced even after discarding any one of
    the three positions. The remaining pair alone suffices. -/
theorem anotherHigh94 {x y : ℕ} (hx : 2^25 ≤ x) (hxy : x < y)
    (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) (k : ℕ) :
    ∃ i p : ℕ, i≤2 ∧ i≠k ∧ p.Prime ∧ p ∣ x+i ∧
      10*(x+i).factorization p < 3*(y+i).factorization p := by
  have step (i : ℕ) (hi : i ≤ 2) (hk : i ≠ k) (hd : ¬ (y+i)^3 ∣ (x+i)^10) :
      ∃ j p : ℕ, j≤2 ∧ j≠k ∧ p.Prime ∧ p ∣ x+j ∧
        10*(x+j).factorization p < 3*(y+j).factorization p := by
    obtain ⟨p,hp,hdp,hp'⟩ := highWitness (by omega : 0<x+i) (by omega : 0<y+i) (hs i hi) hd
    exact ⟨i,p,hi,hk,hp,hdp,hp'⟩
  have hp : ∃ i h : ℕ, i ≤ 1 ∧ (h=1 ∨ h=2) ∧ i+h ≤ 2 ∧ i≠k ∧ i+h≠k := by
    rcases (show k=0 ∨ k=1 ∨ 2≤k by omega) with H|H|H
    · exact ⟨1,1,by omega⟩
    · exact ⟨0,2,by omega⟩
    · exact ⟨0,1,by omega⟩
  obtain ⟨i,h,hi,hh,hj,hk,hk'⟩ := hp
  by_cases d0 : (y+i)^3 ∣ (x+i)^10
  · apply step (i+h) hj hk'
    rw [←add_assoc, ←add_assoc]
    have hy : (x+i)^2 ≤ y+i := by
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · nlinarith
      exact hY
    exact pairHigh94 (by omega : 2^25 ≤ x+i) hy hh d0
  exact step i (by omega) hk d0

/-- Two distinct primes at two distinct positions exceed 10/3 times their
    earlier multiplicities, with no upper bound on the other increases. -/
theorem twoHigh94 {x y : ℕ} (hx : 2^25 ≤ x) (hxy : x < y)
    (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p≠q ∧ p.Prime ∧ q.Prime ∧
      p ∣ x+i ∧ q ∣ x+j ∧ 10*(x+i).factorization p < 3*(y+i).factorization p ∧
      10*(x+j).factorization q < 3*(y+j).factorization q := by
  obtain ⟨i,p,hi,_,hp,hd,hr⟩ := anotherHigh94 hx hxy hY hs 3
  obtain ⟨j,q,hj,hji,hq,he,ht⟩ := anotherHigh94 hx hxy hY hs i
  refine ⟨i,j,p,q,hi,hj,Ne.symm hji,?_,hp,hq,hd,he,hr,ht⟩
  intro hpq
  subst q
  have ha := hp.factorization_pos_of_dvd (by omega : x+i ≠ 0) hd
  have hb := hp.factorization_pos_of_dvd (by omega : x+j ≠ 0) he
  have u := (hp.pow_dvd_iff_le_factorization (by omega : y+i ≠ 0)).mpr (by omega : 4 ≤ (y+i).factorization p)
  have v := (hp.pow_dvd_iff_le_factorization (by omega : y+j ≠ 0)).mpr (by omega : 4 ≤ (y+j).factorization p)
  have l := Nat.pow_le_pow_left hp.two_le 4
  rcases lt_or_gt_of_ne hji with H|H
  · have := Nat.le_of_dvd (by omega : 0 < y+i-(y+j)) (Nat.dvd_sub u v)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < y+j-(y+i)) (Nat.dvd_sub v u)
    omega


end Stage94
#print axioms Stage94.pairHigh94
#print axioms Stage94.anotherHigh94
#print axioms Stage94.twoHigh94
