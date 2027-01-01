import Even100
import Stormer100
import Period100

/-! Upper bound for d when a=b=1. The input is an integral consequence
of a two-logarithm bound, isolated from the elementary steps. -/
namespace Stage100
set_option maxHeartbeats 1500000

def dyadic100 : Prop :=
  ∀ B N k d n : ℕ, 5≤B → Odd B → 0<N → 0<k → B^k<2^N →
    2^N≤B^d → k≤d → d<2^(n+1) →
    B^k < B^(25*(max 21 (n+4))^2) * (2^N-B^k)

theorem growth100 {n : ℕ} (hn : 14≤n) :
    25*(max 21 (n+4))^2 + 2*(n+1) < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hm : max 21 (n+1+4) ≤ max 21 (n+4)+1 := by omega
    rw [pow_succ 2 n]
    have ha := Nat.pow_le_pow_left hm 2
    have hb : 21 ≤ max 21 (n+4) := by omega
    nlinarith only [ha,hb,ih,hn, Nat.mul_le_mul_right (max 21 (n+4)) hb]

theorem height100 {A B c d u v : ℕ}
    (hl : dyadic100) (hA : Odd A) (hB : 1<B) (h4 : B%4=1)
    (hc : 0<c) (hd : 2≤d) (hu : 2≤u)
    (he : A^1+1=2^v*B^c) (hf : B^d=2^u*A^1+1)
    (hk : B^c ∣ 2^u-1) (hcd : c<d) :
    d<2^14 := by
  obtain ⟨_,hs⟩ := even100 hA hB h4 hd hc hu hf hk
  let n := Nat.log 2 d
  let N := u+v
  let k := d-c
  have hn : d<2^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hx : 2^n≤d := Nat.pow_log_le_self _ (by omega)
  have hc' := Nat.one_lt_pow hc.ne' hB
  have hu' := Nat.one_lt_pow (by omega : u≠0) (by decide : 1<2)
  have hy : 2^N * B^c = B^d+(2^u-1) := by
    unfold N
    rw [pow_add,mul_assoc,←he,hf,mul_add,mul_one]
    omega
  have hy' : B^k*B^c=B^d := by rw [←pow_add,Nat.sub_add_cancel hcd.le]
  have ht : B^k<2^N := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B^c)
    rw [hy,hy']
    omega
  have hN : 2^N≤B^d := by
    have hp : 2^u≤B^d := by
      rw [hf]
      exact Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ hA.pow.pos)
    have h := Nat.mul_le_mul_left (2^N) hc'
    omega
  have hr := hl B N k d n (by omega) (Nat.odd_iff.mpr (by omega)) (by unfold N; omega)
    (by unfold k; omega) ht hN (Nat.sub_le _ _) hn
  let f := 25*(max 21 (n+4))^2
  have heq : (2^N-B^k)*B^c=2^u-1 := by rw [Nat.sub_mul,hy,hy',Nat.add_sub_cancel_left]
  have hd' : d<f+2*(n+1) := by
    apply (Nat.pow_lt_pow_iff_right hB).mp
    have hh := Nat.mul_lt_mul_of_pos_right hr (by positivity : 0<B^c)
    rw [hy',mul_assoc,heq] at hh
    rw [pow_add]
    refine hh.trans_le (Nat.mul_le_mul_left _ ?_)
    calc
      2^u-1 ≤ d^2 := by omega
      _ ≤ (2^(n+1))^2 := Nat.pow_le_pow_left hn.le _
      _ ≤ (B^(n+1))^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hB _) _
      _ = B^(2*(n+1)) := by rw [mul_comm 2,pow_mul]
  have hlt : n<14 := by
    by_contra! h
    exact (not_lt_of_ge hx) (hd'.trans (growth100 h))
  exact hn.trans_le (Nat.pow_le_pow_right (by decide) hlt)

end Stage100
