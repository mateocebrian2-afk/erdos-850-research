import Light75
import Binary77

namespace Stage77
open Stage70 Stage72 Stage75 Cubic850
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 650

/-- The two coefficient sums are bounded after extracting 2^v.
Twice the common bound has square less than the prime threshold. -/
def fracOK77 (u j k v : ℕ) (A B : List ℤ) : Bool :=
  good75 u j k v A B && scaledZeroPlus75 (2^v) 1 A &&
    decide ((A.map (fun x => |x|)).sum≤(15500000:ℤ)*2^v ∧
      (B.map (fun x => |x|)).sum≤(15500000:ℤ)*2^v)

/-- Clear fractional exponents by taking powers. In the denominator bound,
use the full factor X^u from the shifted identity. -/
theorem fracBounds77 {p X n u c d Z f j k R : ℕ}
    (hp : 0<p) (hX : X^100 ≤ p^f) (hu : 3≤u) (hZ : 0<Z)
    (hsmall : (2^c)^2<p) (hR : R^2≤p)
    (hE : Z^2*(1+X)^u=1+2^c*p^d)
    (hf : f*j+50 ≤ 100*n)
    (hg : f*(2*k-u)+150+100*d ≤ 200*n) (hku : u≤2*k) :
    X^j*R ≤ p^n ∧ X^k*R*Z < p^n := by
  have H (i : ℕ) : (X^i)^100 ≤ p^(f*i) := by
    rw [←pow_mul,Nat.mul_comm i 100,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left hX _
  have H1 : (X^j*R)^100 ≤ (p^n)^100 := by
    rw [mul_pow,show R^100 = (R^2)^50 by rw [←pow_mul]]
    apply (Nat.mul_le_mul (H j) (Nat.pow_le_pow_left hR 50)).trans
    rw [←pow_add,←pow_mul,Nat.mul_comm n 100]
    exact Nat.pow_le_pow_right hp hf
  have H2 : X^u * Z^2 ≤ 2^c*p^d := by
    have H₁ := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega : X<1+X) (by omega : u≠0)) (by positivity : 0<Z^2)
    rw [hE] at H₁
    rw [mul_comm (X^u)]
    omega
  have H3 : (X^u * Z^2)^100 < p^50 * p^(100*d) := by
    apply (Nat.pow_le_pow_left H2 100).trans_lt
    rw [mul_pow,show (2^c)^100 = ((2^c)^2)^50 by rw [←pow_mul (2^c) 2 50],
        ←pow_mul p d,Nat.mul_comm d 100]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hsmall (by decide)) (by positivity)
  have H4 : (X^k*R*Z)^200 < (p^n)^200 := by
    calc
      _ = ((X^k*R*Z)^2)^100 := by rw [←pow_mul]
      _ = (X^(2*k-u) * R^2 * (X^u*Z^2))^100 := by
        have hpow : X^(2*k-u)*X^u = (X^k)^2 := by
          rw [←pow_add,Nat.sub_add_cancel hku,←pow_mul,Nat.mul_comm k 2]
        congr 1
        rw [mul_pow,mul_pow,←hpow]
        ac_rfl
      _ < p^(f*(2*k-u)) * p^100 * (p^50 * p^(100*d)) := by
        rw [mul_pow,mul_pow]
        apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (H _) (Nat.pow_le_pow_left hR 100))).trans_lt
        exact Nat.mul_lt_mul_of_pos_left H3 (by positivity)
      _ ≤ _ := by
        rw [←pow_add,←pow_add,←pow_add,←pow_mul]
        exact Nat.pow_le_pow_right hp (by omega)
  constructor
  · by_contra! h
    exact H1.not_gt (Nat.pow_lt_pow_left h (by decide))
  · by_contra! h
    exact H4.not_ge (Nat.pow_le_pow_left h _)

theorem fracEval77 {X k v : ℕ} (L : List ℤ) (hx : 0<X) (hlen : L.length≤k+1)
    (hc : (L.map (fun x => |x|)).sum≤(15500000:ℤ)*2^v) :
    2*|eval72 L (X:ℤ)| ≤ (X:ℤ)^k*31000000*2^v := by
  have H := evalBound75 X 1 k (X:ℤ) L (by omega)
    (by rw [abs_of_nonneg (by positivity),pow_one]) hlen
  rw [Nat.one_mul] at H
  have H' := H.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  apply (mul_le_mul_of_nonneg_left H' (by norm_num : (0:ℤ)≤2)).trans
  exact le_of_eq (by ring)

theorem fracSize77 {p X j k Z n v : ℕ} (A B : List ℤ)
    (hx : 0<X) (ha : A.length≤j+1) (hb : B.length≤k+1)
    (hL : (A.map (fun x => |x|)).sum≤(15500000:ℤ)*2^v)
    (hR : (B.map (fun x => |x|)).sum≤(15500000:ℤ)*2^v)
    (hf : X^j*31000000 ≤ p^n) (hg : X^k*31000000*Z < p^n)
    (eps : ℤ) (he : eps=1 ∨ eps= -1) :
    |eval72 B (X:ℤ)*(Z:ℤ)-eps*eval72 A (X:ℤ)| < (p:ℤ)^n*2^v := by
  have h1 : 2*|eval72 B (X:ℤ)*(Z:ℤ)| < (p:ℤ)^n*2^v := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg Z),←mul_assoc]
    apply (mul_le_mul_of_nonneg_right (fracEval77 B hx hb hR) (Int.natCast_nonneg Z)).trans_lt
    rw [mul_right_comm]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact_mod_cast hg
  have h2 : 2*|eps*eval72 A (X:ℤ)| ≤ (p:ℤ)^n*2^v := by
    have H : |eps| = 1 := by rcases he with rfl|rfl <;> norm_num
    rw [abs_mul,H,one_mul]
    apply (fracEval77 A hx ha hL).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by positivity)
  apply (abs_sub _ _).trans_lt
  omega


theorem fracCore77 (p a b c d u Z j k v : ℕ) (A B : List ℤ)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hb : 0<b) (ha : 5≤a) (hca : c<a)
    (hZp : ¬p∣Z)
    (hE : Z^2*(1+p^b*2^a)^u=1+2^c*p^d)
    (htab : fracOK77 u j k v A B=true)
    (hf : (p^b*2^a)^j*31000000 ≤ p^(min (b*(j+k+1)) d))
    (hg : (p^b*2^a)^k*31000000*Z < p^(min (b*(j+k+1)) d)) : False := by
  let x := (p:ℤ)^b*2^a
  let Y := (1+x)^u
  let K := j+k+1
  let n := min (b*K) d
  have hd : n≤d := min_le_right _ _
  have hp0 : 0<(p:ℤ) := by omega
  have hpx : (p:ℤ)∣x := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : b≠0)) _
  have hx : (2:ℤ)^a∣x := dvd_mul_left _ _
  have h32 : (32:ℤ)∣x := (show (2:ℤ)^5∣(2:ℤ)^a from pow_dvd_pow _ ha).trans hx
  have heq : (Z:ℤ)^2*Y=1+2^c*(p:ℤ)^d := by
    unfold Y x
    exact_mod_cast hE
  simp only [fracOK77,Bool.and_eq_true,decide_eq_true_eq] at htab
  obtain ⟨⟨htab,ha2⟩,hL,hR⟩ := htab
  simp only [good75,Bool.and_eq_true,decide_eq_true_eq] at htab
  obtain ⟨⟨hc,hdok⟩,hv,hA,hB,_,_⟩ := htab
  have hres : x^K∣Y*(eval72 A x)^2-(eval72 B x)^2 := padeDiv75 A B u K x hc
  obtain ⟨hBp,hBv⟩ := denomPlus75 p v B x hpmin hp h32 hpx hdok
  have hX : (p:ℤ)^(b*K)∣x^K := by
    unfold x
    rw [pow_mul,mul_pow]
    exact dvd_mul_right _ _
  have hX' : (p:ℤ)^n∣x^K :=
    (pow_dvd_pow _ (show n ≤ b*K from min_le_left _ _)).trans hX
  obtain ⟨eps,he,hdvd⟩ := sign75 p n d c (x^K) Y (eval72 A x) (eval72 B x)
    Z hp (by omega) hd hBp (by exact_mod_cast hZp) hX' hres heq
  have hsize : |eval72 B x * (Z:ℤ) - eps * eval72 A x| < (p:ℤ)^n*2^v := by
    have hcast : ((p^b*2^a : ℕ):ℤ)=x := by unfold x; push_cast; rfl
    have hX0 : 0<p^b*2^a := by have := hp.pos; positivity
    have H := fracSize77 A B hX0 hA hB hL hR hf hg eps he
    rw [hcast] at H
    exact H
  have htwo : (2:ℤ)^v ∣ eval72 B x*(Z:ℤ)-eps*eval72 A x := by
    have hdA : (2:ℤ)^v ∣ eval72 A x := by
      simpa only [one_mul] using scaledDvdPlus75 _ _ _ _ h32 ha2
    obtain ⟨w,_,hw⟩ := hBv
    exact dvd_sub (dvd_mul_of_dvd_left ⟨w,hw⟩ _) (dvd_mul_of_dvd_right hdA _)
  have hh := lightZero75 hp (by omega) htwo hdvd hsize
  have hval : c+2*v<a*K := by
    have H := Nat.mul_le_mul_right (j+k) ha
    unfold K
    rw [Nat.mul_add,mul_one]
    omega
  exact noCollision75 a c d K v p _ _ _ _ _ _ (hp.odd_of_ne_two (by omega))
    hval hx hBv heq hres he hh


set_option linter.unusedVariables false in
theorem frac77 {p q a c d t u r E j k v : ℕ}
    (h : (p,q,a,6,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15)
    (hheight : (2^a)^100≤p^E) (A B : List ℤ) (hc : fracOK77 u j k v A B=true)
    (hf : (600+E)*j+50 ≤ 100*min (6*(j+k+1)) d)
    (hg : (600+E)*(2*k-u)+150+100*d ≤ 200*min (6*(j+k+1)) d)
    (hku : u ≤ 2*k) (hd1 : d≤300) : False := by
  have hsmall := tinyC77 h hpmin hca hd1
  obtain ⟨hp,hq,h5,h11,ha,hc3,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨hr1,_,_,_,_,hto,ha5,_⟩ :=
    positive_core hp hq h5 h11 ha hc3 h6 hb (by omega) hr hu ho ht hx hy
  rw [hr1,pow_one] at hx
  have hEven : Even (t-u) := by
    rcases hto with ⟨m,hm⟩
    rcases ho with ⟨n,hn⟩
    exact ⟨m-n,by omega⟩
  obtain ⟨i,hi⟩ := hEven
  have hT : 3^(t-u)=(3^i)^2 := by rw [hi,←two_mul,Nat.mul_comm 2 i,pow_mul]
  have hE := shifted70 p q a 6 c d t u (by omega) hx hy
  rw [hT] at hE
  have hX : (p^6*2^a)^100 ≤ p^(600+E) := by
    rw [mul_pow,←pow_mul p 6 100,pow_add]
    exact Nat.mul_le_mul_left _ hheight
  have hR : 31000000^2 ≤ p := (by decide : 31000000^2 ≤ 970000000000000).trans hpmin.le
  obtain ⟨hF,hG⟩ := fracBounds77 hp.pos hX hu (by positivity) hsmall hR hE hf hg hku
  have hZp : ¬p∣3^i := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) (hp.dvd_of_dvd_pow h)
  exact fracCore77 p a 6 c d u (3^i) j k v A B hp hpmin hb ha5 hca hZp hE hc hF hG

end Stage77
#print axioms Stage77.fracBounds77
#print axioms Stage77.fracEval77
#print axioms Stage77.fracSize77
#print axioms Stage77.fracCore77
#print axioms Stage77.frac77
