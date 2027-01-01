import Close75
import TwoPlus75

namespace Stage75
open Stage70 Stage72 Cubic850
set_option maxHeartbeats 1500000

/-- A certificate with independent numerator and denominator degrees. -/
def good75 (u j k v : ℕ) (A B : List ℤ) : Bool :=
  cert75 A B u (j+k+1) && denomOKPlus75 v B &&
    decide (2*v≤5*(j+k) ∧ A.length≤j+1 ∧ B.length≤k+1 ∧
      (A.map (fun x => |x|)).sum≤(970000000000000:ℤ)^2 ∧
      (B.map (fun x => |x|)).sum≤(970000000000000:ℤ)^2)

/-- The height exclusion gives a saving of (b/2)(u-1) powers of p. -/
theorem saving75 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    b*u + (b/2)*(u-1) < d ∧ 3^(t-u) < p^(d-b*u-(b/2)*(u-1)) := by
  have hh := inverse75 h hpmin hca hu15
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  have H := (extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca).2.2
  have hbin : p^((b/2)*(u-1)) ≤ 2^(u*a-c) := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left hh.le _).trans
    rw [←pow_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_comm a u]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : p^(b*u + (b/2)*(u-1)) * 3^(t-u) < p^d := by
    rw [pow_add,Nat.mul_comm b u]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbin)).trans_lt H
  have hd' : b*u + (b/2)*(u-1) < d :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mp
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans_lt he)
  refine ⟨hd',?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := p^(b*u + (b/2)*(u-1)))
  rw [←pow_add,show b*u + (b/2)*(u-1) + (d-b*u-(b/2)*(u-1)) = d by omega]
  exact he

/-- The arithmetic obstruction works with any certified pair (j,k).
    The precision used is the smaller of d and the polynomial vanishing
    order multiplied by b. -/
theorem adaptiveCore75 (p a b c d u Z e j k v : ℕ) (A B : List ℤ)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hb : 0<b) (ha : 5≤a) (hca : c<a)
    (hheight : 2^a≤p^e) (hw : b*u+(b/2)*(u-1)<d)
    (hZ : Z^2<p^(d-b*u-(b/2)*(u-1)))
    (hZp : ¬p∣Z)
    (hE : Z^2*(1+p^b*2^a)^u=1+2^c*p^d)
    (htab : good75 u j k v A B=true)
    (hf : (b+e)*j+3 ≤ min (b*(j+k+1)) d)
    (hg : 2*((b+e)*k+3)+d ≤ 2*min (b*(j+k+1)) d + b*u + (b/2)*(u-1)) : False := by
  let x := (p:ℤ)^b*2^a
  let Y := (1+x)^u
  let K := j+k+1
  let n := min (b*K) d
  have hd : n≤d := min_le_right _ _
  have hg' : 2*((b+e)*k+2)+(d-b*u-(b/2)*(u-1))+2≤2*n := by
    dsimp [n,K]
    omega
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
  have hBs := degreeSizeSum75 p (b+e) k x B hpmin hxsize (hB1.trans hp2) hB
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
  have hsize := size75 p Z n ((b+e)*j+2) ((b+e)*k+2) (d-b*u-(b/2)*(u-1))
    (eval72 A x) (eval72 B x) hpmin hZ hAs hBs hf hg' eps he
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


theorem adapt75 {p q a b c d t u r e j k v : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15)
    (hheight : 2^a≤p^e) (A B : List ℤ) (hc : good75 u j k v A B=true)
    (hf : (b+e)*j+3 ≤ min (b*(j+k+1)) d)
    (hg : 2*((b+e)*k+3)+d ≤ 2*min (b*(j+k+1)) d + b*u + (b/2)*(u-1)) : False := by
  obtain ⟨hw,hZ⟩ := saving75 h hpmin hca hu15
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
  rw [hT] at hE hZ
  have hZp : ¬p∣3^i := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) (hp.dvd_of_dvd_pow h)
  exact adaptiveCore75 p a b c d u (3^i) e j k v A B hp hpmin hb ha5 hca hheight hw
    hZ hZp hE hc hf hg

end Stage75
#print axioms Stage75.saving75
#print axioms Stage75.adaptiveCore75
#print axioms Stage75.adapt75
