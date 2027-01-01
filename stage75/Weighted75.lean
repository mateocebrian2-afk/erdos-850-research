import Adaptive75

namespace Stage75
open Stage70 Stage72 Cubic850
set_option maxHeartbeats 1500000

/-- Absorb u−1 powers of the actual binary height before applying its upper
    bound. This uses the full height saving even in the middle of an interval. -/
theorem weightedBound75 {p a b c d t u e k n : ℕ}
    (hp : 1<p) (hca : c<a) (hheight : 2^a≤p^e)
    (hprod : p^(u*b) * 2^(u*a-c) * 3^(t-u) < p^d)
    (hg : 2*((b+e)*k+3)+d ≤ 2*n+b*u+e*(u-1)) (hku : u-1 ≤ 2*k) :
    (p^b*2^a)^(2*k) * 3^(t-u) * p^4 < (p^(n-1))^2 := by
  have hp0 : 0<p := by omega
  have hbin : (2^a)^(u-1) ≤ 2^(u*a-c) := by
    rw [←pow_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_comm a u]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : p^(b*u) * (2^a)^(u-1) * 3^(t-u) < p^d := by
    rw [Nat.mul_comm b u]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbin)).trans_lt hprod
  have hsub : e*(2*k-(u-1)) + e*(u-1) = e*(2*k) := by
    rw [←Nat.mul_add, Nat.sub_add_cancel hku]
  have hpow : b*(2*k)+e*(2*k-(u-1))+d+4 ≤ b*u+(n-1)*2 := by
    rw [Nat.add_mul] at hg
    rw [show e*(2*k)=2*(e*k) by ring] at hsub
    rw [show b*(2*k)=2*(b*k) by ring]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := p^(b*u))
  calc
    _ = p^(b*(2*k)) * (2^a)^(2*k-(u-1)) *
        (p^(b*u) * (2^a)^(u-1) * 3^(t-u)) * p^4 := by
          rw [mul_pow,pow_mul p b (2*k),
            show (2^a)^(2*k) = (2^a)^(2*k-(u-1)) * (2^a)^(u-1) by
              rw [←pow_add,Nat.sub_add_cancel hku]]
          ring
    _ < p^(b*(2*k)) * (p^e)^(2*k-(u-1)) * p^d * p^4 := by
      refine Nat.mul_lt_mul_of_pos_right ?_ (by positivity)
      exact Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hheight _)) he (by positivity)
    _ ≤ _ := by
      rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right hp0 hpow

/-- Use the full size X^k before multiplying by Z, rather than
    bounding B and Z as independent quantities. -/
theorem weightedSize75 {p X k Z n f : ℕ} (A : ℤ) (B : List ℤ)
    (hp : 2≤p) (hx : 0<X) (ha : |A| ≤ (p:ℤ)^f)
    (hb : B.length≤k+1) (hcoeff : (B.map (fun x => |x|)).sum≤(p:ℤ)^2)
    (hf : f+1≤n) (hg : X^(2*k) * Z^2 * p^4 < (p^(n-1))^2)
    (eps : ℤ) (he : eps=1 ∨ eps= -1) :
    |eval72 B (X:ℤ)*(Z:ℤ)-eps*A| < (p:ℤ)^n := by
  have hp1 : (1:ℤ) ≤ p := by omega
  have hbs : |eval72 B (X:ℤ)| ≤ (X:ℤ)^k * (p:ℤ)^2 := by
    have H := evalBound75 X 1 k (X:ℤ) B (by omega)
      (by rw [abs_of_nonneg (by positivity),pow_one]) hb
    rw [Nat.one_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left hcoeff (by positivity))
  have hs : (X^k*p^2*Z)^2 < (p^(n-1))^2 := by
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm k 2,
      show 2*2=4 by decide,mul_right_comm]
    exact hg
  have h1 : |eval72 B (X:ℤ)*(Z:ℤ)| < (p:ℤ)^(n-1) := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg Z)]
    apply (mul_le_mul_of_nonneg_right hbs (Int.natCast_nonneg Z)).trans_lt
    have hlt : X^k*p^2*Z < p^(n-1) := by
      by_contra! h
      exact hs.not_ge (Nat.pow_le_pow_left h _)
    exact_mod_cast hlt
  have h2 : |eps*A| ≤ (p:ℤ)^(n-1) := by
    have H : |eps| = 1 := by rcases he with rfl|rfl <;> norm_num
    rw [abs_mul,H,one_mul]
    exact ha.trans (pow_le_pow_right₀ hp1 (by omega))
  apply (abs_sub _ _).trans_lt
  apply (add_lt_add_of_lt_of_le h1 h2).trans_le
  rw [←two_mul]
  calc
    _ ≤ (p:ℤ)*(p:ℤ)^(n-1) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    _ = _ := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤n)]

theorem weightedCore75 (p a b c d u Z e j k v : ℕ) (A B : List ℤ)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hb : 0<b) (ha : 5≤a) (hca : c<a)
    (hheight : 2^a≤p^e)
    (hZ : (p^b*2^a)^(2*k) * Z^2 * p^4 < (p^(min (b*(j+k+1)) d - 1))^2)
    (hZp : ¬p∣Z)
    (hE : Z^2*(1+p^b*2^a)^u=1+2^c*p^d)
    (htab : good75 u j k v A B=true)
    (hf : (b+e)*j+3 ≤ min (b*(j+k+1)) d)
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
  simp only [good75,Bool.and_eq_true,decide_eq_true_eq] at htab
  obtain ⟨⟨hc,hdok⟩,hv,hA,hB,hA1,hB1⟩ := htab
  have hp2 : (970000000000000:ℤ)^2≤(p:ℤ)^2 :=
    pow_le_pow_left₀ (by norm_num) (by omega) _
  have hAs := degreeSizeSum75 p (b+e) j x A hpmin hxsize (hA1.trans hp2) hA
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
  have hsize : |eval72 B x * (Z:ℤ) - eps * eval72 A x| < (p:ℤ)^n := by
    have hcast : ((p^b*2^a : ℕ):ℤ)=x := by unfold x; push_cast; rfl
    have hX0 : 0<p^b*2^a := by have := hp.pos; positivity
    have H := weightedSize75 (n := n) (Z := Z) (eval72 A x) B (by omega : 2≤p)
      hX0 hAs hB (hB1.trans hp2) hf hZ eps he
    rw [hcast] at H
    exact H
  have hh : eval72 B x*(Z:ℤ)-eps*eval72 A x=0 := by
    by_contra hn
    have H := Int.le_of_dvd (abs_pos.mpr hn) (show (p:ℤ)^n ∣ |eval72 B x*(Z:ℤ)-eps*eval72 A x| by
      rcases le_total 0 (eval72 B x*(Z:ℤ)-eps*eval72 A x) with h|h
      · rw [abs_of_nonneg h]; exact hdvd
      · rw [abs_of_nonpos h]; exact dvd_neg.mpr hdvd)
    exact hsize.not_ge H
  have hval : c+2*v<a*K := by
    have H := Nat.mul_le_mul_right (j+k) ha
    unfold K
    rw [Nat.mul_add,mul_one]
    omega
  exact noCollision75 a c d K v p _ _ _ _ _ _ (hp.odd_of_ne_two (by omega))
    hval hx hBv heq hres he hh


theorem weighted75 {p q a b c d t u r e j k v : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15)
    (hheight : 2^a≤p^e) (A B : List ℤ) (hc : good75 u j k v A B=true)
    (hf : (b+e)*j+3 ≤ min (b*(j+k+1)) d)
    (hg : 2*((b+e)*k+3)+d ≤ 2*min (b*(j+k+1)) d + b*u + e*(u-1))
    (hku : u-1 ≤ 2*k) : False := by
  obtain ⟨hp,hq,h5,h11,ha,hc3,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨hr1,_,_,_,_,hto,ha5,_⟩ :=
    positive_core hp hq h5 h11 ha hc3 h6 hb (by omega) hr hu ho ht hx hy
  have hprod := (extremosFuertes21 hp hq h5 h11 ha hc3 h6 hb hd hr hu ho ht hx hy hca).2.2
  have hZ := weightedBound75 hp.one_lt hca hheight hprod hg hku
  rw [hr1,pow_one] at hx
  have hEven : Even (t-u) := by
    rcases hto with ⟨m,hm⟩
    rcases ho with ⟨n,hn⟩
    exact ⟨m-n,by omega⟩
  obtain ⟨i,hi⟩ := hEven
  have hT : 3^(t-u)=(3^i)^2 := by rw [hi,←two_mul,Nat.mul_comm 2 i,pow_mul]
  have hE := shifted70 p q a b c d t u (by omega) hx hy
  rw [hT] at hE hZ
  have hZp : ¬p∣3^i := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) (hp.dvd_of_dvd_pow h)
  exact weightedCore75 p a b c d u (3^i) e j k v A B hp hpmin hb ha5 hca hheight
    hZ hZp hE hc hf

end Stage75
#print axioms Stage75.weightedBound75
#print axioms Stage75.weightedSize75
#print axioms Stage75.weightedCore75
#print axioms Stage75.weighted75
