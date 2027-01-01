import FlipGrowth100

/-! Small c for d=1. The finite check uses kernel reduction of integers only. -/
namespace Stage100
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def sieve100 (v u c : ℕ) : Bool :=
  let A := 2^v-1
  let B := 2^u*A+1
  decide ((2^v*B^c-1) % A^(max (c+2) 5) ≠ 0)

private theorem sieveAll100 :
    ((List.range 6).all fun v => (List.range 10).all fun u =>
      (List.range 63).all fun c => sieve100 (v+2) (u+2) (c+1)) = true := by
  decide +kernel

theorem smallMersenne100 {a A B c u v : ℕ} (hA : 3≤A) (hB : 1<B)
    (hu : 2≤u) (hv : 2≤v) (ha : 2^u<a) (hac : A≤2*c+1) (hc : 0<c)
    (he : A^a+1=2^v*B^c) (hf : B=2^u*A+1) (hm : A+1=2^v) :
    64≤c := by
  by_contra! h
  have hh : B≤a*A := by nlinarith
  have hx : A^a+1≤(A+1)*B^64 := by
    rw [he,hm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h.le)
  have hy := (sizeEst100 (le_refl 64) hA (by omega) hh hx).1
  have hv' : v<8 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have hu' : u<12 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have ht := List.all_eq_true.mp sieveAll100 (v-2) (List.mem_range.mpr (by omega))
  have hs := List.all_eq_true.mp ht (u-2) (List.mem_range.mpr (by omega))
  have hr := List.all_eq_true.mp hs (c-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hv,Nat.sub_add_cancel hu,Nat.sub_add_cancel hc] at hr
  have hu2 := Nat.pow_le_pow_right (by decide : 0<2) hu
  have hk : c+1<a := by
    apply (Nat.pow_lt_pow_iff_right (by omega : 1<A)).mp
    have hg : A<B := by nlinarith
    have h1 := Nat.pow_lt_pow_left hg hc.ne'
    have h2 := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0<A)
    rw [pow_succ]
    rw [←hm,add_mul,one_mul,mul_comm A] at he
    have h3 := Nat.one_lt_pow hc.ne' hB
    omega
  have h4 : A^(max (c+2) 5)∣2^v*B^c-1 := by
    rw [←he,Nat.add_sub_cancel]
    exact pow_dvd_pow _ (by omega)
  simp only [sieve100,show 2^v-1=A by omega,←hf,decide_eq_true_eq] at hr
  exact hr (Nat.mod_eq_zero_of_dvd h4)

end Stage100
