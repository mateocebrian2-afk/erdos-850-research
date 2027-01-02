import TransferProfile118
import StableProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

def frameProfile118 (u v i q : ℕ) (S : Finset ℕ) (c d : ℕ) :=
  0<c ∧ c∣v ∧ supported114 (base114 u v i) d ∧ q ∈ S ∧
  ∀ p ∈ S, Nat.Prime p ∧ p∣base114 u v i ∧ ¬p∣d

def rowProfile118 (u v i : ℕ) (S : Finset ℕ) (c d M k z r : ℕ) :=
  (poly112 z u v i).gcd v=c ∧
  0<r ∧ r.primeFactors=S ∧ (∀ p ∈ S, p^k∣r) ∧
  d*r ≡ target114 z u v i [MOD M] ∧ c*d*r ≡ poly112 z u v i [MOD M] ∧
  (∀ p ∈ S, ∀ e : ℕ, p^e∣M → p^e∣target114 z u v i) ∧
  ∀ p ∈ (pool114 u v).primeFactors, p ∉ S →
    (target114 z u v i).factorization p=d.factorization p

theorem rowSelectProfile118 {l : Ultrafilter ℕ} (ht : (l : Filter ℕ) ≤ atTop)
    {u v i q : ℕ} {a z : ℕ → ℕ} (hv : 0<v) (hP : 0<pool114 u v)
    (hq : q.Prime) (hb : q∣base114 u v i)
    (ha : ∀ n : ℕ, supported114 (base114 u v i) (a n))
    (hh : ∀ n : ℕ, a n ≡ target114 (z n) u v i [MOD pool114 u v*n.factorial])
    (hf : ∀ n e : ℕ, q^e∣pool114 u v*n.factorial → q^e∣target114 (z n) u v i) :
    ∃ S : Finset ℕ, ∃ c d : ℕ, frameProfile118 u v i q S c d ∧
      ∀ M k : ℕ, 0<M → ∀ᶠ n in (l : Filter ℕ),
        ∃ r : ℕ, rowProfile118 u v i S c d M k (z n) r := by
  let P := pool114 u v
  have hB := Nat.pos_of_dvd_of_pos (baseDvd114 u v i) hP
  obtain ⟨S,d,hs,hd,hnd,he⟩ := stableProfile118 (l:=l) hB ha
  obtain ⟨c,hc⟩ := finiteProfile118 (l:=l) (a:=fun n => (poly112 (z n) u v i).gcd v)
    (b:=v) (Eventually.of_forall (fun _ => Nat.gcd_le_right _ hv))
  have hs' (p : ℕ) (h : p ∈ S) := Nat.mem_primeFactors.mp ((hs p).mp h).1
  have hqS : q ∈ S := by
    refine (hs q).mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hb,hB.ne'⟩,?_⟩
    intro k
    filter_upwards [precisionProfile118 ht P (pow_pos hq.pos k)] with n hn
    rw [←hq.pow_dvd_iff_le_factorization (ha n).1.ne',(hh n).dvd_iff hn]
    exact hf n k hn
  obtain ⟨m,hm⟩ := hc.exists
  refine ⟨S,c,d,⟨by rw [←hm];exact Nat.gcd_pos_of_pos_right _ hv,
    by rw [←hm];exact Nat.gcd_dvd_right _ _,hd,hqS,
    fun p h => ⟨(hs' p h).1,(hs' p h).2.1,hnd p h⟩⟩,?_⟩
  intro M k hm'
  have hg : ∀ᶠ n in (l : Filter ℕ), ∀ p ∈ S, k+M+1 ≤ (a n).factorization p :=
    (eventually_all_finset _).mpr (fun p h => ((hs p).mp h).2 _)
  have he' := eventualProfile118 ht (fun n => (ha n).1) hh he
  filter_upwards [he,hg,he',hc,precisionProfile118 ht P hm'] with n hn hg' ht' hc' hm''
  obtain ⟨r,hr,hra,hrS,hrk⟩ := splitProfile118 (k:=k+M) (ha n).1 hd.1
    (fun p h => ⟨(hs' p h).1,hnd p h,hg' p h⟩) hn
  have hd' : d*r ≡ target114 (z n) u v i [MOD M] := by
    rw [hra]
    exact (hh n).of_dvd hm''
  refine ⟨r,hc',hr,hrS,fun p h => (pow_dvd_pow p (Nat.le_add_right k M)).trans (hrk p h),
    hd',?_,?_,ht'⟩
  · rw [mul_assoc,←hc']
    exact valueEq116 hd'
  intro p h e hpm
  have hle : e ≤ M := ((Nat.lt_two_pow_self (n:=e)).le.trans
    (Nat.pow_le_pow_left (hs' p h).1.two_le e)).trans (Nat.le_of_dvd hm' hpm)
  apply (hd'.dvd_iff hpm).mp
  exact dvd_mul_of_dvd_right ((pow_dvd_pow p (hle.trans (Nat.le_add_left _ _))).trans (hrk p h)) _

end Stage118
