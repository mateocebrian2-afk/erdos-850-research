import Cert75
import Choice75
import Sign75
import Collision75
import Size75
import SquareGap70

namespace Stage75
open Stage70 Stage72
set_option maxHeartbeats 1500000

/-- Apply any verified Padé witness whose degrees fit the size bounds. -/
theorem one75 (p a b c d u Z k : ℕ)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hb : 6≤b) (ha : 4≤a) (hca : c<a)
    (hheight : 2^a≤p^(b/2)) (hZ : Z^2<p^(d-b*u))
    (hZp : ¬p∣Z)
    (hE : Z^2*(1+p^b*2^a)^u=1+2^c*p^d)
    (hd : b*(3*k+1)≤d)
    (hf : (b+b/2)*(2*k)+2+1≤b*(3*k+1))
    (hg : 2*((b+b/2)*k+2)+(d-b*u)+2≤2*(b*(3*k+1)))
    (htab : check75 k u=true) : False := by
  let x := (p:ℤ)^b*2^a
  let Y := (1+x)^u
  let A := num75 k u
  let B := den75 k u
  let K := 3*k+1
  let v := val75 k
  have hp0 : 0<(p:ℤ) := by omega
  have hpx : (p:ℤ)∣x := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : b≠0)) _
  have hx : (2:ℤ)^a∣x := dvd_mul_left _ _
  have h16 : (16:ℤ)∣x := (show (2:ℤ)^4∣(2:ℤ)^a from pow_dvd_pow _ ha).trans hx
  have hxsize : |x|≤(p:ℤ)^(b+b/2) := by
    unfold x
    rw [abs_of_nonneg (by positivity),pow_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hheight) (by positivity)
  have heq : (Z:ℤ)^2*Y=1+2^c*(p:ℤ)^d := by
    unfold Y x
    exact_mod_cast hE
  simp only [check75,Bool.and_eq_true,decide_eq_true_eq] at htab
  obtain ⟨⟨hc,hdok⟩,hv,hA,hB,hA1,hB1⟩ := htab
  have hp2 : (970000000000000:ℤ)^2≤(p:ℤ)^2 :=
    pow_le_pow_left₀ (by norm_num) (by omega) _
  have hAs := degreeSizeSum75 p (b+b/2) (2*k) x A hpmin hxsize (hA1.trans hp2) hA
  have hBs := degreeSizeSum75 p (b+b/2) k x B hpmin hxsize (hB1.trans hp2) hB
  have hres : x^K∣Y*(eval72 A x)^2-(eval72 B x)^2 := padeDiv75 A B u K x hc
  obtain ⟨hBp,hBv⟩ := denom75 p v B x hpmin hp h16 hpx hdok
  have hX : (p:ℤ)^(b*K)∣x^K := by
    unfold x
    rw [pow_mul,mul_pow]
    exact dvd_mul_right _ _
  obtain ⟨eps,he,hdvd⟩ := sign75 p (b*K) d c (x^K) Y (eval72 A x) (eval72 B x)
    Z hp (by omega) hd hBp (by exact_mod_cast hZp) hX hres heq
  have hsize := size75 p Z (b*K) ((b+b/2)*(2*k)+2) ((b+b/2)*k+2) (d-b*u)
    (eval72 A x) (eval72 B x) hpmin hZ hAs hBs hf hg eps he
  have hh : eval72 B x*(Z:ℤ)-eps*eval72 A x=0 := by
    by_contra hn
    have H := Int.le_of_dvd (abs_pos.mpr hn) (show (p:ℤ)^(b*K) ∣ |eval72 B x*(Z:ℤ)-eps*eval72 A x| by
      rcases le_total 0 (eval72 B x*(Z:ℤ)-eps*eval72 A x) with h|h
      · rw [abs_of_nonneg h]; exact hdvd
      · rw [abs_of_nonpos h]; exact dvd_neg.mpr hdvd)
    exact hsize.not_ge H
  have hval : c+2*v<a*K := by
    have H := Nat.mul_le_mul_right (3*k) ha
    unfold v K
    rw [Nat.mul_add,mul_one]
    omega
  exact noCollision75 a c d K v p _ _ _ _ _ _ (hp.odd_of_ne_two (by omega))
    hval hx hBv heq hres he hh

/-- Uniform exclusion for the gap 2b < d−bu ≤ 40b.
    No coprimality hypotheses on the exponent pairs enter this step. -/
theorem gap75 (p q a b c d t u : ℕ)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hb : 6≤b) (ha : 4≤a) (hca : c<a) (htu : u≤t)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hto : Odd t)
    (hheight : 2^a≤p^(b/2)) (hbd : (u+2)*b<d) (hw : d-b*u≤40*b)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) : False := by
  obtain ⟨k,hk,hk13,hd,hf,hg⟩ := choose75 b u d hb hu.1 hbd hw
  have hEven : Even (t-u) := by
    rcases hto with ⟨m,hm⟩
    rcases hu.2.2 with ⟨n,hn⟩
    exact ⟨m-n,by omega⟩
  obtain ⟨r,hr⟩ := hEven
  have hT : 3^(t-u)=(3^r)^2 := by rw [hr,←two_mul,Nat.mul_comm 2 r,pow_mul]
  have hbu : b*u≤d := by rw [add_mul,mul_comm u b] at hbd; omega
  have hE := shifted70 p q a b c d t u htu hx hy
  have hZ := shiftUpper70 p q a b c d t u hp.pos hca (by have := hu.1; omega) htu hbu hx hy
  rw [hT] at hE hZ
  have hZp : ¬p∣3^r := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) (hp.dvd_of_dvd_pow h)
  exact one75 p a b c d u (3^r) k hp hpmin hb ha hca hheight hZ hZp hE
    hd hf hg (all75 k u hk hk13 hu)

end Stage75
#print axioms Stage75.one75
#print axioms Stage75.gap75
