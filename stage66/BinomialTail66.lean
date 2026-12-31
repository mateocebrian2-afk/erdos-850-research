import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic
namespace Stage66
open Finset
set_option maxHeartbeats 0

def altSum66 (f : Nat→Int) (n : Nat) : Int :=
  ∑ j ∈ range n, (-1:Int)^j*f j

theorem signedBounds66 (f : Nat→Int) (n : Nat) (hf0 : 0<f 0)
    (hmono : ∀ j<n, f j<f (j+1)) :
    0<(-1:Int)^n*altSum66 f (n+1) ∧ (-1:Int)^n*altSum66 f (n+1)≤f n := by
  induction n with
  | zero =>
    simp [altSum66,hf0]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih (fun j hj => hmono j (by omega))
    have hsq : (-1:Int)^n*(-1:Int)^n=1 := by
      rw [←pow_add,show n+n=2*n by omega,pow_mul]
      norm_num
    have H : (-1:Int)^(n+1)*altSum66 f (n+2) =
        f (n+1)-(-1:Int)^n*altSum66 f (n+1) := by
      rw [show altSum66 f (n+2)=altSum66 f (n+1)+(-1:Int)^(n+1)*f (n+1) by
        unfold altSum66; rw [show n+2=n+1+1 by omega,Finset.sum_range_succ]]
      rw [pow_succ]
      calc
        _ = ((-1:Int)^n*(-1:Int)^n)*f (n+1)-(-1:Int)^n*altSum66 f (n+1) := by ring
        _ = _ := by rw [hsq,one_mul]
    rw [H]
    have hm := hmono n (by omega)
    omega

def trunc66 (m D k : Nat) : Int :=
  altSum66 (fun j => (D.choose j:Int)*(m:Int)^j) k

/-- All omitted terms are divisible by m^k. -/
theorem truncDvd66 (m D k : Nat) (hk : k≤D+1) :
    (m:Int)^k∣(1-(m:Int))^D-trunc66 m D k := by
  have H : (1-(m:Int))^D = ∑ j ∈ range (D+1), (-(m:Int))^j*(D.choose j:Int) := by
    rw [sub_eq_add_neg,add_comm,add_pow]
    simp
  have HT : trunc66 m D k = ∑ j ∈ range k, (-(m:Int))^j*(D.choose j:Int) := by
    unfold trunc66 altSum66
    apply Finset.sum_congr rfl
    intro j hj
    rw [show -(m:Int)=(-1:Int)*(m:Int) by ring,mul_pow]
    ring
  rw [H,HT,show D+1=k+(D+1-k) by omega,Finset.sum_range_add,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  rw [pow_add,show -(m:Int)=(-1:Int)*(m:Int) by ring,mul_pow]
  exact ⟨(-1:Int)^k*(((-1:Int)*(m:Int))^j)*(D.choose (k+j):Int),by ring⟩

/-- The alternating truncation is positive and shorter than half the
    modulus whenever all coefficient digits fit. -/
theorem truncBounds66 (m D k : Nat) (hm : 1<m) (hk : Odd k) (hkD : k≤D+1)
    (hcoeff : ∀ j<k, D.choose j<m)
    (hlast : 2*D.choose (k-1)<m) :
    0<trunc66 m D k ∧ 2*trunc66 m D k<(m:Int)^k := by
  obtain ⟨r,hr⟩ := hk
  let f : Nat→Int := fun j => (D.choose j:Int)*(m:Int)^j
  have hf0 : 0<f 0 := by simp [f]
  have hinc : ∀ j<2*r, f j<f (j+1) := by
    intro j hj
    have hc : (D.choose j:Int)<m := by exact_mod_cast hcoeff j (by omega)
    have hpos : 0<(m:Int)^j := by positivity
    have hcp : (1:Nat)≤D.choose (j+1) := Nat.succ_le_iff.mpr (Nat.choose_pos (by omega))
    have hcp' : (1:Int)≤D.choose (j+1) := by exact_mod_cast hcp
    have H1 := mul_lt_mul_of_pos_right hc hpos
    have H2 := mul_le_mul_of_nonneg_right hcp' (show (0:Int)≤(m:Int)^(j+1) by positivity)
    dsimp [f]
    rw [pow_succ] at H2 ⊢
    nlinarith only [H1,H2]
  obtain ⟨H1,H2⟩ := signedBounds66 f (2*r) hf0 hinc
  have hsgn : (-1:Int)^(2*r)=1 := by rw [pow_mul]; norm_num
  rw [hsgn,one_mul] at H1 H2
  have hlast' : (2:Int)*(D.choose (2*r):Int)<m := by
    have HH : k-1=2*r := by omega
    rw [HH] at hlast
    exact_mod_cast hlast
  have he : k=2*r+1 := by omega
  unfold trunc66
  rw [he]
  refine ⟨H1,?_⟩
  have H := mul_lt_mul_of_pos_right hlast' (show (0:Int)<(m:Int)^(2*r) by positivity)
  have HB := mul_le_mul_of_nonneg_left H2 (show (0:Int)≤2 by decide)
  dsimp [f] at HB
  rw [pow_succ]
  nlinarith only [H,HB]

/-- Joint-modulus lower bound. If the binomial tail fits, a power of
    two congruent to (m-1)^D cannot be small. D and truncation depth
    k are odd; the latter may be smaller than u. -/
theorem jointBinomialLower66 (m D k J : Nat)
    (hm : 1<m) (hD : Odd D) (hk : Odd k) (hkD : k≤D+1)
    (hcoeff : ∀ j<k, D.choose j<m)
    (hlast : 2*D.choose (k-1)<m)
    (h : (m:Int)^k∣((m:Int)-1)^D-(2:Int)^J) :
    m^k<2*2^J := by
  obtain ⟨hs,hsb⟩ := truncBounds66 m D k hm hk hkD hcoeff hlast
  have hd := truncDvd66 m D k hkD
  have hneg : ((m:Int)-1)^D=-(1-(m:Int))^D := by
    rw [show (m:Int)-1=-(1-(m:Int)) by ring,hD.neg_pow]
  rw [hneg] at h
  have H : (m:Int)^k∣(2:Int)^J+trunc66 m D k := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := hd
    exact ⟨-(x+y),by linarith only [hx,hy]⟩
  have hpos : 0<(2:Int)^J+trunc66 m D k := by positivity
  have Hle := Int.le_of_dvd hpos H
  exact_mod_cast (show (m:Int)^k<2*(2:Int)^J by linarith only [hsb,Hle])

#print axioms Stage66.truncDvd66
#print axioms Stage66.truncBounds66
#print axioms Stage66.jointBinomialLower66
end Stage66
