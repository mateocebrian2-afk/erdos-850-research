import Unit100
import SmallExponent101

/-! A purely arithmetic reduction to a 2-adic interpolation estimate.
The size conditions do not use the center or any analytic theorem. -/
namespace Stage101
open Stage99 Stage100
set_option maxHeartbeats 1800000

private theorem scale101 {A B b c d u n : ℕ} (hA : Odd A) (hB : 1<B) (h4 : B%4=1)
    (hd : 2≤d) (hc : 0<c) (hu : 2≤u) (hf : B^d=2^u*A^b+1) (hk : B^c ∣ 2^u-1)
    (hn : d<2^(n+1)) : u≤2*n := by
  let s := (B-1).factorization 2
  let e := d.factorization 2
  have he : u=s+e := (smallBase100 hA hB h4 hd hf).2.2
  have hs : 2≤s := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : B-1≠0)).mp
    (show 2^2 ∣ B-1 by omega)
  have hdiv : 2^s ∣ B-1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : B-1≠0)).mpr le_rfl
  have hb := Nat.le_of_dvd (show 0<B-1 by omega) hdiv
  obtain ⟨q,hq⟩ := (dvd_pow_self B hc.ne').trans hk
  have hpow : 1<2^u := Nat.one_lt_pow (by omega) (by decide)
  have hprod : 2^u=B*q+1 := by omega
  have hq' : 2^s≤q+1 := by
    apply Nat.le_of_dvd (by omega)
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hdiv q)).mp
    rw [show (B-1)*q+(q+1)=2^u by
      rw [hprod,Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left q (by omega : 0<B)
      omega]
    exact pow_dvd_pow _ (by omega)
  have hle : s+s≤u := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add,hprod]
    nlinarith only [Nat.mul_le_mul_right q (show 2^s+1≤B by omega),
      Nat.mul_le_mul_left (2^s+1) hq']
  have he' : e<n+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_of_dvd (by omega : 0<d)
      ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl)).trans_lt hn)
  omega

theorem dyadicSize101 {A B b c d u v n : ℕ} (hA : 1<A) (hB : 1<B)
    (oA : Odd A) (h4 : B%4=1) (ob : Odd b) (hc : 0<c) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (he : A^1+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (hn : d<2^(n+1)) :
    c<d ∧ B^c∣2^u-1 ∧ 4∣d ∧ u≤2*n ∧ B<2^u ∧ 3^b≤d^3 ∧
    2^(u+v) ∣ B^d+2^u-1 := by
  have hc' : c<d := by
    have hh := positiveCross99 hA hc (by omega) (by omega) he hf
    rw [one_mul] at hh
    exact (Nat.le_mul_of_pos_left c ob.pos).trans_lt hh
  have oB := Nat.odd_iff.mpr (by omega : B%2=1)
  have hk := (flipOrder99 oA oB (by decide : Odd 1) ob he hf).2.1
  rw [min_eq_left hc'.le,mul_one] at hk
  obtain ⟨hd4,hsize⟩ := even100 oA hB h4 (by omega) hc hu hf hk
  have hu' := Nat.one_lt_pow (by omega : u≠0) (by decide : 1<2)
  have hBu := Nat.le_of_dvd (by omega : 0<2^u-1) ((dvd_pow_self B hc.ne').trans hk)
  have hu2 := scale101 oA hB h4 (by omega) hc hu hf hk hn
  refine ⟨hc',hk,hd4,hu2,by omega,smallExponent101 hB h4 hd hd4 hf (by omega),?_⟩
  rw [pow_one] at he
  have h1 : 2^v ∣ A^b+1 :=
    (show 2^v∣A+1 by rw [he]; exact dvd_mul_right _ _).trans
      (by simpa using ob.nat_add_dvd_pow_add_pow A 1)
  rw [hf,show 2^u*A^b+1+2^u-1=2^u*(A^b+1) by rw [mul_add,mul_one]; omega,pow_add]
  exact Nat.mul_dvd_mul_left _ h1

private theorem growthLift101 {n : ℕ} (hn : 36≤n) : 1024*n^5≤2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have hh := Nat.pow_le_pow_left (by omega : 36*(n+1)≤37*n) 5
    rw [mul_pow,mul_pow] at hh
    nlinarith only [ih,hh,Nat.zero_le (n^5)]

theorem precision101 {A B b c d u v n : ℕ} (hA : 1<A) (hB : 1<B)
    (oA : Odd A) (h4 : B%4=1) (ob : Odd b) (hc : 0<c) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (he : A^1+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (hn : d<2^(n+1)) (hlo : 2^n≤d) (hn0 : 36≤n) :
    u≤2*n ∧ B<2^u ∧ b<2*n+2 ∧ 256*n^4≤u+v ∧
    2^(256*n^4) ∣ B^d+2^u-1 := by
  obtain ⟨_,hk,_,hu',hB',hb,hl⟩ := dyadicSize101 hA hB oA h4 ob hc hd hu hv he hf hn
  have hb' : b<2*n+2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp
    apply hb.trans_lt
    apply (Nat.pow_lt_pow_left hn (by decide : 3≠0)).trans_le
    rw [show 2*n+2=2*(n+1) by omega,pow_mul 3,←pow_mul 2,mul_comm (n+1),pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2^3≤3^2) _
  have hu0 := Nat.one_lt_pow (by omega : u≠0) (by decide : 1<2)
  have hA' : A < 2^(u+v) := by
    have hh := Nat.le_of_dvd (by omega : 0<2^u-1) hk
    rw [pow_one] at he
    rw [pow_add,mul_comm]
    have := Nat.mul_le_mul_left (2^v) (show B^c≤2^u by omega)
    omega
  have hl' : d < u+(u+v)*b := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add 2 u,pow_mul 2 (u+v)]
    have hh := Nat.pow_lt_pow_left (by omega : 2<B) hd.ne'
    have hm := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hA' ob.pos.ne') (by positivity : 0<2^u)
    omega
  have hh : 256*n^4≤u+v := by
    by_contra! h
    have hm := Nat.mul_le_mul h.le hb'.le
    have hg := growthLift101 hn0
    have hh' := Nat.mul_le_mul_left (n^4) hn0
    have hl'' := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 1≤4)
    rw [pow_one] at hl''
    nlinarith only [hm,hg,hh',hl'',hlo,hl',hu',hn0]
  exact ⟨hu',hB',hb',hh,(pow_dvd_pow _ hh).trans hl⟩

/-- The arithmetic inequality proved in the accompanying interpolation note.
This proposition is an explicit input to the bounded reduction below. -/
def interpolation101 : Prop :=
  ∀ B d u n : ℕ, 1<B → B%4=1 → 2≤u → u≤2*n → B<2^u →
    36≤n → 2^n≤d → d<2^(n+1) → ¬ 2^(256*n^4) ∣ B^d+2^u-1

theorem boundedUnit101 {A B b c d u v : ℕ} (hA : 1<A) (hB : 1<B)
    (oA : Odd A) (h4 : B%4=1) (ob : Odd b) (hc : 0<c) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (he : A^1+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (hi : interpolation101) : d<2^36 ∧ u≤70 := by
  have hh : d<2^36 := by
    by_contra! h
    have hn0 := Nat.le_log_of_pow_le (by decide : 1<2) h
    have hn := Nat.lt_pow_succ_log_self (by decide : 1<2) d
    have hlo := Nat.pow_log_le_self 2 hd.ne'
    obtain ⟨hu',hB',_,_,hl⟩ := precision101 hA hB oA h4 ob hc hd hu hv he hf hn hlo hn0
    exact hi B d u _ hB h4 hu hu' hB' hn0 hlo hn hl
  exact ⟨hh,(dyadicSize101 (n:=35) hA hB oA h4 ob hc hd hu hv he hf hh).2.2.2.1⟩

end Stage101
