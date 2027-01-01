import Weighted75
import Binary75

namespace Stage75
open Stage70 Stage72 Cubic850
set_option maxHeartbeats 1500000

/-- After extracting the common divisor 2^v, each coefficient sum
    is bounded by p/2. -/
def lightOK75 (u j k v : ℕ) (A B : List ℤ) : Bool :=
  good75 u j k v A B && scaledZeroPlus75 (2^v) 1 A &&
    decide ((A.map (fun x => |x|)).sum≤(485000000000000:ℤ)*2^v ∧
      (B.map (fun x => |x|)).sum≤(485000000000000:ℤ)*2^v)

/-- Retain all u powers of X from the shifted identity. -/
theorem lightBound75 {p X c d Z u f k n : ℕ}
    (hp : 1<p) (hX : X≤p^f) (hu : 3≤u) (hZ : 0<Z) (hsmall : 2^c<p)
    (hE : Z^2*(1+X)^u=1+2^c*p^d)
    (hg : 2*(f*k+1)+d+1 ≤ 2*n+f*u) (hku : u≤2*k) :
    X^(2*k) * Z^2 * p^2 < (p^n)^2 := by
  have hp0 : 0<p := by omega
  have H : X^u * Z^2 < p^(d+1) := by
    have H₁ := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega : X<1+X) (by omega : u≠0)) (by positivity : 0<Z^2)
    have H₂ := Nat.mul_lt_mul_of_pos_right hsmall (by positivity : 0<p^d)
    rw [hE] at H₁
    rw [mul_comm (X^u),pow_succ' p d]
    omega
  have hsub : f*(2*k-u)+f*u = 2*(f*k) := by
    rw [←Nat.mul_add,Nat.sub_add_cancel hku]
    ring
  calc
    _ = X^(2*k-u) * (X^u * Z^2) * p^2 := by
      rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hku]
    _ < (p^f)^(2*k-u) * p^(d+1) * p^2 := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _))
      exact Nat.mul_lt_mul_of_pos_left H (by positivity)
    _ ≤ _ := by
      rw [←pow_mul,←pow_add,←pow_add,←pow_mul]
      exact Nat.pow_le_pow_right hp0 (by omega)

/-- Combine the binary factor shared by both polynomials with the full
    p-adic precision. -/
theorem lightZero75 {p n v : ℕ} {D : ℤ}
    (hp : p.Prime) (hp2 : 2<p) (h2 : (2:ℤ)^v ∣ D) (hd : (p:ℤ)^n ∣ D)
    (hs : |D| < (p:ℤ)^n * 2^v) : D=0 := by
  have hpI := Nat.prime_iff_prime_int.mp hp
  have hnot : ¬ (p:ℤ) ∣ (2:ℤ)^v := by
    intro hy
    have h := hpI.dvd_of_dvd_pow hy
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) h
    omega
  have hprod : (p:ℤ)^n * 2^v ∣ D := by
    obtain ⟨z,hz⟩ := h2
    rw [hz] at hd
    obtain ⟨w,hw⟩ := hpI.pow_dvd_of_dvd_mul_left n hnot hd
    exact ⟨w, by rw [hz,hw]; ring⟩
  by_contra hn
  apply hs.not_ge
  apply Int.le_of_dvd (abs_pos.mpr hn)
  rcases le_total 0 D with h|h
  · rw [abs_of_nonneg h]; exact hprod
  · rw [abs_of_nonpos h]; exact dvd_neg.mpr hprod

theorem lightEval75 {p Y k f v : ℕ} (x : ℤ) (L : List ℤ)
    (hp : 970000000000000<p) (hy : 0<Y) (hx : |x|≤(Y:ℤ)^f)
    (hlen : L.length≤k+1)
    (hc : (L.map (fun x => |x|)).sum≤(485000000000000:ℤ)*2^v) :
    2*|eval72 L x| ≤ (Y:ℤ)^(f*k)*(p:ℤ)*2^v := by
  have H := evalBound75 Y f k x L (by omega) hx hlen
  have H' := H.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  apply (mul_le_mul_of_nonneg_left H' (by norm_num : (0:ℤ)≤2)).trans
  rw [show 2*((Y:ℤ)^(f*k)*(485000000000000*2^v)) =
       (Y:ℤ)^(f*k)*970000000000000*2^v by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by omega) (by positivity))
    (by positivity)

/-- Bound the signed difference with the common divisor left in place. -/
theorem lightSize75 {p X k Z n f v : ℕ} (A : ℤ) (B : List ℤ)
    (hp : 970000000000000<p) (hx : 0<X) (ha : 2*|A| ≤ (p:ℤ)^f*2^v)
    (hb : B.length≤k+1) (hcoeff : (B.map (fun x => |x|)).sum≤(485000000000000:ℤ)*2^v)
    (hf : f≤n) (hg : X^(2*k) * Z^2 * p^2 < (p^n)^2)
    (eps : ℤ) (he : eps=1 ∨ eps= -1) :
    |eval72 B (X:ℤ)*(Z:ℤ)-eps*A| < (p:ℤ)^n*2^v := by
  have hp1 : (1:ℤ) ≤ p := by omega
  have hbs := lightEval75 (f := 1) (X:ℤ) B hp hx
    (by rw [abs_of_nonneg (by positivity),pow_one]) hb hcoeff
  rw [Nat.one_mul] at hbs
  have hs : (X^k*p*Z)^2 < (p^n)^2 := by
    rw [mul_pow,mul_pow,←pow_mul,Nat.mul_comm k 2,mul_right_comm]
    exact hg
  have h1 : 2*|eval72 B (X:ℤ)*(Z:ℤ)| < (p:ℤ)^n*2^v := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg Z),←mul_assoc]
    apply (mul_le_mul_of_nonneg_right hbs (Int.natCast_nonneg Z)).trans_lt
    rw [mul_right_comm]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    have hlt : X^k*p*Z < p^n := by
      by_contra! h
      exact hs.not_ge (Nat.pow_le_pow_left h _)
    exact_mod_cast hlt
  have h2 : 2*|eps*A| ≤ (p:ℤ)^n*2^v := by
    have H : |eps| = 1 := by rcases he with rfl|rfl <;> norm_num
    rw [abs_mul,H,one_mul]
    exact ha.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 hf) (by positivity))
  apply (abs_sub _ _).trans_lt
  omega

theorem lightCore75 (p a b c d u Z e j k v : ℕ) (A B : List ℤ)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hb : 0<b) (ha : 5≤a) (hca : c<a)
    (hheight : 2^a≤p^e)
    (hZ : (p^b*2^a)^(2*k) * Z^2 * p^2 < (p^(min (b*(j+k+1)) d))^2)
    (hZp : ¬p∣Z)
    (hE : Z^2*(1+p^b*2^a)^u=1+2^c*p^d)
    (htab : lightOK75 u j k v A B=true)
    (hf : (b+e)*j+1 ≤ min (b*(j+k+1)) d)
    : False := by
  let x := (p:ℤ)^b*2^a
  let Y := (1+x)^u
  let K := j+k+1
  let n := min (b*K) d
  have hd : n≤d := min_le_right _ _
  have hp0 : 0<(p:ℤ) := by omega
  have hpx : (p:ℤ)∣x := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : b≠0)) _
  have hx : (2:ℤ)^a∣x := dvd_mul_left _ _
  have h32 : (32:ℤ)∣x := (show (2:ℤ)^5∣(2:ℤ)^a from pow_dvd_pow _ ha).trans hx
  have hxsize : |x|≤(p:ℤ)^(b+e) := by
    unfold x
    rw [abs_of_nonneg (by positivity),pow_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hheight) (by positivity)
  have heq : (Z:ℤ)^2*Y=1+2^c*(p:ℤ)^d := by
    unfold Y x
    exact_mod_cast hE
  simp only [lightOK75,Bool.and_eq_true,decide_eq_true_eq] at htab
  obtain ⟨⟨htab,ha2⟩,hL,hR⟩ := htab
  simp only [good75,Bool.and_eq_true,decide_eq_true_eq] at htab
  obtain ⟨⟨hc,hdok⟩,hv,hA,hB,_,_⟩ := htab
  have hAs : 2*|eval72 A x| ≤ (p:ℤ)^((b+e)*j+1)*2^v := by
    rw [pow_succ]
    exact lightEval75 x A hpmin hp.pos hxsize hA hL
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
    have H := lightSize75 (n := n) (Z := Z) (eval72 A x) B hpmin
      hX0 hAs hB hR hf hZ eps he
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


theorem light75 {p q a b c d t u r e j k v : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15)
    (hheight : 2^a≤p^e) (A B : List ℤ) (hc : lightOK75 u j k v A B=true)
    (hf : (b+e)*j+1 ≤ min (b*(j+k+1)) d)
    (hg : 2*((b+e)*k+1)+d+1 ≤ 2*min (b*(j+k+1)) d + (b+e)*u)
    (hku : u ≤ 2*k) (hd1 : d≤1000) : False := by
  have hsmall := smallC75 h hpmin hca hd1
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
  have hE := shifted70 p q a b c d t u (by omega) hx hy
  rw [hT] at hE
  have hX : p^b*2^a ≤ p^(b+e) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hheight
  have hZ := lightBound75 hp.one_lt hX hu (by positivity) hsmall hE hg hku
  have hZp : ¬p∣3^i := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) (hp.dvd_of_dvd_pow h)
  exact lightCore75 p a b c d u (3^i) e j k v A B hp hpmin hb ha5 hca hheight
    hZ hZp hE hc hf

end Stage75
#print axioms Stage75.lightBound75
#print axioms Stage75.lightZero75
#print axioms Stage75.lightEval75
#print axioms Stage75.lightSize75
#print axioms Stage75.lightCore75
#print axioms Stage75.light75
