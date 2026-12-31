import InverseCap62
namespace Stage62
open Real
set_option maxHeartbeats 0

def degreeCap62 (u : Nat) : Nat := 2*u*(700000001000+26200000000*u)

theorem integerDegreeCap62 (d u : Nat) (hu : 3≤u)
    (hd : (d:ℝ)<2*(u:ℝ)*(cap62 u+1000)) : d≤degreeCap62 u := by
  have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<u by exact_mod_cast (show 0<u by omega))
  unfold cap62 at hd
  have H' : (d:ℝ)≤2*(u:ℝ)*(700000001000+26200000000*(u:ℝ)) := by
    have H'' : 700000000000+26200000000*log (u:ℝ)+1000≤
        700000001000+26200000000*(u:ℝ) := by linarith
    exact hd.le.trans (mul_le_mul_of_nonneg_left H'' (by positivity))
  unfold degreeCap62
  exact_mod_cast H'

def heightBound62 (D u : Nat) : Nat :=
  (6*D)^(14*u^3*D^3)*3^(8*u^2*D^3*(D+u))

def primeBound62 (D u : Nat) : Nat := 3^(heightBound62 D u+1)

/-- Theorem 2.1 of Berczes-Evertse-Gyory (2013), specialized over Q with
    S={infinity}, f(X)=2^r X^d+1 and coefficient 3^s. See README for the
    explicit, conservative integer upper bound and verification of
    nonzero discriminant. This is a named external proposition. -/
def BEGBound62 : Prop :=
  ∀ (D d u r s x y : Nat), 2≤d → d≤D → 3≤u → r<d → s<u →
    0<x → 0<y → 2^r*x^d+1=3^s*y^u →
    x≤primeBound62 D u ∧ y≤primeBound62 D u

theorem normalizedRight62 (p q c d t u : Nat)
    (hy : 2^c*p^d+1=3^t*q^u) :
    2^(c%d)*(2^(c/d)*p)^d+1=3^(t%u)*(3^(t/u)*q)^u := by
  calc
    _ = 2^c*p^d+1 := by
      rw [mul_pow,←mul_assoc,←pow_mul,←pow_add,Nat.mul_comm (c/d) d,Nat.mod_add_div]
    _ = _ := hy
    _ = _ := by
      rw [mul_pow,←mul_assoc,←pow_mul,←pow_add,Nat.mul_comm (t/u) u,Nat.mod_add_div]

theorem primeCaps62 (D p q c d t u : Nat)
    (hp : 0<p) (hq : 0<q) (hd : 2≤d) (hD : d≤D) (hu : 3≤u)
    (hy : 2^c*p^d+1=3^t*q^u) (hBEG : BEGBound62) :
    p≤primeBound62 D u ∧ q≤primeBound62 D u := by
  obtain ⟨H1,H2⟩ := hBEG D d u (c%d) (t%u) (2^(c/d)*p) (3^(t/u)*q)
    hd hD hu (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (by positivity) (by positivity) (normalizedRight62 p q c d t u hy)
  exact ⟨(Nat.le_mul_of_pos_left p (by positivity)).trans H1,
    (Nat.le_mul_of_pos_left q (by positivity)).trans H2⟩

theorem leTwoPow62 (n : Nat) : n≤2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have H : 0<(2:Nat)^n := by positivity
    omega

def box62 (u : Nat) : Nat := 3*primeBound62 (degreeCap62 u) u+degreeCap62 u+1

/-- A classical effective finite box for every fixed u in the inverse
    orientation; does not use any recent abc claim. This is not a feasible
    exhaustive numerical search and does not bound u itself. -/
theorem inverseFixedUBox62 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 100000000<p) (hb : 6≤b) (hca : c<a)
    (hbd : (u+2)*b<d) (hu : 3≤u) (htu : 2*u<t) (ht : t<2*p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hhalf : p^(2*b)≤3^(t-u)) (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u)
    (hm : MatveevQThree62) (hBEG : BEGBound62) :
    p<box62 u ∧ q<box62 u ∧ a<box62 u ∧ b<box62 u ∧
      c<box62 u ∧ d<box62 u ∧ t<box62 u := by
  have H := inverseCap62 p q a b c d t u hp hpmin hb hca hbd hu htu ht hx hy hhalf htern hm
  have hD := integerDegreeCap62 d u hu H.2.2.2.1
  have H0 : b≤d := by
    have H := Nat.le_mul_of_pos_left b (show 0<u+2 by omega)
    omega
  have hq : 0<q := by
    have H : 0<2^a*p^b := by positivity
    omega
  obtain ⟨hpB,hqB⟩ := primeCaps62 (degreeCap62 u) p q c d t u hp.pos hq (by omega) hD hu hy hBEG
  have ha3q : a≤3*q := (leTwoPow62 a).trans ((Nat.le_mul_of_pos_right (2^a) (pow_pos hp.pos b)).trans (by omega))
  unfold box62
  omega

#print axioms Stage62.normalizedRight62
#print axioms Stage62.inverseFixedUBox62
end Stage62
