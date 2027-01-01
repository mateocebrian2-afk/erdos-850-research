import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A two-sided upper bound for the product of the reduced denominators.
    The parameters a and b correspond to a downward cap a+1 and an upward
    cap b+1. The proof keeps the excess above each cap and requires no
    hypothesis on prime supports or on the number of primes. -/
namespace Stage95
set_option maxHeartbeats 1800000

def block95 (x : ℕ) := x*(x+1)*(x+2)

def part95 (x y a : ℕ) := x / Nat.gcd x (y^a)

/-- At a = 1 this is the product of the three reduced denominators. -/
def tail95 (x y a : ℕ) :=
  part95 x y a * part95 (x+1) (y+1) a * part95 (x+2) (y+2) a

def mass95 (x y : ℕ) :=
  Nat.gcd x y * Nat.gcd (x+1) (y+1) * Nat.gcd (x+2) (y+2)

/-- The exponent at a prime with multiplicities r,s is
    max(0, min(r,s) - |r-s|). In particular all neutral primes are retained. -/
def core95 (x y : ℕ) :=
  Nat.gcd x y / Nat.gcd (Nat.gcd x y) (part95 x y 1 * part95 y x 1)

def quiet95 (x y : ℕ) :=
  core95 x y * core95 (x+1) (y+1) * core95 (x+2) (y+2)

theorem partPos95 {x : ℕ} (hx : 0 < x) (y a : ℕ) : 0 < part95 x y a :=
  Nat.div_pos (Nat.gcd_le_left _ hx) (Nat.gcd_pos_of_pos_left _ hx)

theorem tailPos95 {x : ℕ} (hx : 0 < x) (y a : ℕ) : 0 < tail95 x y a :=
  Nat.mul_pos (Nat.mul_pos (partPos95 hx _ _) (partPos95 (by omega) _ _))
    (partPos95 (by omega) _ _)

theorem corePos95 {x : ℕ} (hx : 0 < x) (y : ℕ) : 0 < core95 x y := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  exact Nat.div_pos (Nat.gcd_le_left _ hg) (Nat.gcd_pos_of_pos_left _ hg)

theorem quietPos95 {x : ℕ} (hx : 0 < x) (y : ℕ) : 0 < quiet95 x y :=
  Nat.mul_pos (Nat.mul_pos (corePos95 hx _) (corePos95 (by omega) _))
    (corePos95 (by omega) _)

private theorem valuationPart {x y : ℕ} (hx : 0<x) (hy : 0<y) (a p : ℕ) :
    (part95 x y a).factorization p =
    x.factorization p - min (x.factorization p) (a * y.factorization p) := by
  unfold part95
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hx.ne' (by positivity), Nat.factorization_pow]
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul]

theorem valuationCore95 {x y : ℕ} (hx : 0<x) (hy : 0<y) (p : ℕ) :
    let r := x.factorization p
    let s := y.factorization p
    (core95 x y).factorization p = min r s - ((r-s)+(s-r)) := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  have hd := partPos95 hx y 1
  have hn := partPos95 hy x 1
  unfold core95
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hg.ne' (by positivity), Nat.factorization_gcd hx.ne' hy.ne',
      Nat.factorization_mul hd.ne' hn.ne']
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.add_apply,
    valuationPart hx hy,valuationPart hy hx,one_mul]
  omega

private theorem oneSide (r s a : ℕ) (h : s ≤ r) :
    r + a*(s-(r-s)) ≤ (a+1)*s + (r-min r ((a+1)*s)) := by
  by_cases hs : s ≤ r-s
  · rw [Nat.sub_eq_zero_of_le hs,mul_zero]
    omega
  by_cases ha : a=0
  · rw [ha,zero_mul,zero_add,one_mul]
    omega
  have hm := Nat.mul_le_mul_right (r-s) (show 1≤a by omega)
  have he := Nat.sub_add_cancel (by omega : r-s ≤ s)
  have he' := congrArg (a * ·) he
  simp only [mul_add] at he'
  rw [one_mul] at hm
  rw [add_mul,one_mul]
  omega

private theorem weighted (r s a b : ℕ) :
    b*r + a*s + a*b*(min r s - ((r-s)+(s-r))) ≤
      (a*b+a+b)*min r s + b*(r-min r ((a+1)*s)) + a*(s-min s ((b+1)*r)) := by
  rcases le_total s r with h|h
  · rw [min_eq_right h, Nat.sub_eq_zero_of_le h,add_zero]
    have h' := Nat.mul_le_mul_left b (oneSide r s a h)
    linarith only [h', Nat.zero_le (a*(s-min s ((b+1)*r)))]
  rw [min_eq_left h, Nat.sub_eq_zero_of_le h,zero_add]
  have h' := Nat.mul_le_mul_left a (oneSide s r b h)
  linarith only [h', Nat.zero_le (b*(r-min r ((a+1)*s)))]

theorem localGap95 {x y : ℕ} (hx : 0<x) (hy : 0<y) (a b : ℕ) :
    x^b * y^a * core95 x y ^ (a*b) ∣
      Nat.gcd x y ^ (a*b+a+b) * part95 x y (a+1) ^ b * part95 y x (b+1) ^ a := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  have hz := corePos95 hx y
  have hd := partPos95 hx y (a+1)
  have hn := partPos95 hy x (b+1)
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Nat.factorization_gcd hx.ne' hy.ne']
  intro p
  simp only [Finsupp.add_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul,
    valuationCore95 hx hy, valuationPart hx hy, valuationPart hy hx]
  exact weighted _ _ _ _

theorem jointGap95 {x y : ℕ} (hx : 0<x) (hy : 0<y) (a b : ℕ) :
    block95 x ^ b * block95 y ^ a * quiet95 x y ^ (a*b) ∣
      mass95 x y ^ (a*b+a+b) * tail95 x y (a+1) ^ b * tail95 y x (b+1) ^ a := by
  let L (i : ℕ) := (x+i)^b * (y+i)^a * core95 (x+i) (y+i) ^ (a*b)
  let R (i : ℕ) := Nat.gcd (x+i) (y+i) ^ (a*b+a+b) *
      part95 (x+i) (y+i) (a+1) ^ b * part95 (y+i) (x+i) (b+1) ^ a
  have h (i : ℕ) : L i ∣ R i := localGap95 (by omega) (by omega) _ _
  have hl : block95 x ^ b * block95 y ^ a * quiet95 x y ^ (a*b) = L 0 * L 1 * L 2 := by
    unfold block95 quiet95 L
    simp only [mul_pow,add_zero]
    ring
  have hr : mass95 x y ^ (a*b+a+b) * tail95 x y (a+1) ^ b * tail95 y x (b+1) ^ a =
      R 0 * R 1 * R 2 := by
    unfold mass95 tail95 R
    simp only [mul_pow,add_zero]
    ring
  rw [hl,hr]
  exact mul_dvd_mul (mul_dvd_mul (h 0) (h 1)) (h 2)

private theorem localDenom (x y : ℕ) : part95 x y 1 * Nat.gcd x y = x := by
  unfold part95
  rw [pow_one]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem splitGap95 (x y : ℕ) : tail95 x y 1 * mass95 x y = block95 x := by
  calc
    _ = (part95 x y 1 * Nat.gcd x y) *
      (part95 (x+1) (y+1) 1 * Nat.gcd (x+1) (y+1)) *
      (part95 (x+2) (y+2) 1 * Nat.gcd (x+2) (y+2)) := by unfold tail95 mass95; ring
    _ = _ := by rw [localDenom,localDenom,localDenom]; rfl

theorem massGap95 {x y : ℕ} (hxy : x<y) : mass95 x y ∣ 2*(y-x) := by
  let G (i : ℕ) := Nat.gcd (x+i) (y+i)
  have hg (i : ℕ) : G i ∣ y-x := by
    have d := Nat.dvd_sub (Nat.gcd_dvd_right (x+i) (y+i)) (Nat.gcd_dvd_left (x+i) (y+i))
    rwa [show y+i-(x+i)=y-x by omega] at d
  have hp : (G 0).Coprime (G 1) :=
    Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x))
  have hl := Nat.lcm_dvd (hp.mul_dvd_of_dvd_of_dvd (hg 0) (hg 1)) (hg 2)
  have hd : Nat.gcd (G 0 * G 1) (G 2) ∣ 2 := by
    have u : Nat.gcd (G 0 * G 1) (G 2) ∣ x*(x+1) := (Nat.gcd_dvd_left _ _).trans
      (mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    have v : Nat.gcd (G 0 * G 1) (G 2) ∣ x+2 := (Nat.gcd_dvd_right _ _).trans
      (Nat.gcd_dvd_left _ _)
    have w := dvd_add u v
    rw [show x*(x+1)+(x+2)=x*(x+2)+2 by ring] at w
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right v x)).mp w
  change G 0 * G 1 * G 2 ∣ 2*(y-x)
  rw [←Nat.gcd_mul_lcm]
  exact mul_dvd_mul hd hl

/-- For D the product of the reduced denominators, the left side is
    D^(ab+a+b) times the a-th power of the upper block and a correction
    for primes with relatively small changes. -/
theorem denomQuiet95 {x y : ℕ} (hx : 0<x) (hy : 0<y) (a b : ℕ) :
    tail95 x y 1 ^ (a*b+a+b) * block95 y ^ a * quiet95 x y ^ (a*b) ∣
      block95 x ^ (a*b+a) * tail95 x y (a+1) ^ b * tail95 y x (b+1) ^ a := by
  have h := jointGap95 hx hy a b
  have hX : 0 < block95 x := by unfold block95; positivity
  apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hX b)
  rw [show block95 x^b * (tail95 x y 1^(a*b+a+b) * block95 y^a * quiet95 x y^(a*b)) =
        tail95 x y 1^(a*b+a+b) * (block95 x^b * block95 y^a * quiet95 x y^(a*b)) by ring]
  rw [show block95 x^b * (block95 x^(a*b+a) * tail95 x y (a+1)^b * tail95 y x (b+1)^a) =
        tail95 x y 1^(a*b+a+b) * (mass95 x y^(a*b+a+b) * tail95 x y (a+1)^b *
        tail95 y x (b+1)^a) by
        rw [← splitGap95 x y, mul_pow, mul_pow]
        ring]
  exact mul_dvd_mul (dvd_refl _) h

theorem denom95 {x y : ℕ} (hx : 0<x) (hy : 0<y) (a b : ℕ) :
    tail95 x y 1 ^ (a*b+a+b) * block95 y ^ a ∣
      block95 x ^ (a*b+a) * tail95 x y (a+1) ^ b * tail95 y x (b+1) ^ a :=
  (dvd_mul_right _ _).trans (denomQuiet95 hx hy a b)

theorem gapQuiet95 {x y : ℕ} (hx : 0<x) (hxy : x<y) (a b : ℕ) :
    block95 x ^ b * block95 y ^ a * quiet95 x y ^ (a*b) ∣
      (2*(y-x))^(a*b+a+b) * tail95 x y (a+1) ^ b * tail95 y x (b+1) ^ a :=
  (jointGap95 hx (hx.trans hxy) a b).trans
    (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (massGap95 hxy) _) (dvd_refl _)) (dvd_refl _))

theorem gap95 {x y : ℕ} (hx : 0<x) (hxy : x<y) (a b : ℕ) :
    block95 x ^ b * block95 y ^ a ∣
      (2*(y-x))^(a*b+a+b) * tail95 x y (a+1) ^ b * tail95 y x (b+1) ^ a :=
  (dvd_mul_right _ _).trans (gapQuiet95 hx hxy a b)

end Stage95
#print axioms Stage95.denomQuiet95
#print axioms Stage95.gapQuiet95
