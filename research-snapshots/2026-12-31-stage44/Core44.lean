import Constants43

namespace Erdos850.N44
set_option maxHeartbeats 1000000

def H : ℕ := 10^12

/-- Bounded projective uniqueness: a congruence implies exact equality
    when both cross-products are smaller than the modulus. -/
theorem slopeUnique {N B D R S : ℕ}
    (hB : B < H) (hD : D < B) (hR : R < H) (hS : S < R)
    (hN : H*H ≤ N) (hc : Nat.Coprime B D) (hr : Nat.Coprime R S)
    (he : B*S ≡ D*R [MOD N]) : B=R ∧ D=S := by
  have hH : 0 < H := by decide
  have h1 : B*S < N := (Nat.mul_lt_mul_of_lt_of_lt hB (hS.trans hR)).trans_le hN
  have h2 : D*R < N := (Nat.mul_lt_mul_of_lt_of_lt (hD.trans hB) hR).trans_le hN
  have E := he.eq_of_lt_of_lt h1 h2
  have hbr : B ∣ R := hc.dvd_of_dvd_mul_left (by rw [←E]; exact dvd_mul_right _ _)
  have hrb : R ∣ B := hr.dvd_of_dvd_mul_left (by rw [mul_comm S B,E]; exact dvd_mul_left _ _)
  have hEq := Nat.dvd_antisymm hbr hrb
  subst R
  have hpos : 0 < B := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hpos (by simpa [mul_comm D B] using E.symm)⟩

/-- The projective cap is smaller whenever a common factor is known. -/
theorem chart {B D M : ℕ} (hm : 0 < M) (hc : B.Coprime D) :
    let A := B.gcd M
    let r := M/A
    let v := B/A
    0 < A ∧ A ∣ B ∧ A ∣ M ∧ v.Coprime r ∧
      ∃ z : ℕ, z < r ∧ v*z ≡ D [MOD r] ∧ D ≡ v*z [MOD r] := by
  dsimp only
  let A := B.gcd M
  let r := M/A
  let v := B/A
  have hA : 0 < A := Nat.gcd_pos_of_pos_right _ hm
  have hd : A ∣ M := Nat.gcd_dvd_right _ _
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hm hd) hA
  have hv : v.Coprime r := Nat.coprime_div_gcd_div_gcd hA
  let z := (((v : ZMod r)⁻¹).val * D)%r
  have hz : v * z ≡ D [MOD r] := by
    have hh : v * (((v : ZMod r)⁻¹).val * D) ≡ D [MOD r] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [←mul_assoc,ZMod.mul_val_inv hv,one_mul]
    exact ((Nat.mod_modEq _ r).mul_left v).trans hh
  exact ⟨hA,Nat.gcd_dvd_left _ _,hd,hv,z,Nat.mod_lt _ hr,hz,hz.symm⟩

/-- All slopes in a chart reduce to a single residue per multiplier v
    once the chart period exceeds the height. -/
theorem chartResidue {B D M A r v z : ℕ}
    (hA : 0 < A) (hB : B=A*v) (hD : D<B) (hcap : B<H)
    (hr : M=A*r) (hM : H*H ≤ M) (hz : D ≡ v*z [MOD r]) :
    v < (H+A-1)/A ∧ D = (v*z)%r := by
  have hAl : A < H := by
    have hv : 0 < v := by
      by_contra! h
      have : v=0 := by omega
      simp [this] at hB
      omega
    have hh := Nat.le_mul_of_pos_right A hv
    omega
  have hrl : H ≤ r := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_lt_of_lt hAl h
    omega
  have hv' : v < (H+A-1)/A := by
    apply (Nat.lt_div_iff_mul_lt hA).mpr
    have htmp : (v+1)*A ≤ H+A-1 := by
      rw [Nat.add_mul,one_mul,mul_comm v A]
      omega
    -- use the successor form of division
    have eq : v*A=A*v := Nat.mul_comm _ _
    omega
  exact ⟨hv', (Nat.mod_eq_of_lt (hD.trans (hcap.trans_le hrl))).symm.trans hz⟩

/-- Power reduction for arbitrary auxiliary primes. -/
theorem powerResidue {l x y z : ℕ} (hl : l.Prime) (hz : ¬ l ∣ z)
    (he : x ≡ y [MOD l-1]) : z^x ≡ z^y [MOD l] := by
  have hh := Nat.ModEq.pow_card_sub_one_eq_one hl (hl.coprime_iff_not_dvd.mpr hz).symm
  have aux (n : ℕ) : z^(n%(l-1)) ≡ z^n [MOD l] := by
    have h := ((hh.pow (n/(l-1))).mul_left (z^(n%(l-1)))).symm
    rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at h
    exact h
  exact (aux x).symm.trans (by rw [show x%(l-1)=y%(l-1) from he]; exact aux y)

theorem projLocal {p q a b c d t u R S l J e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hl : l.Prime) (h3 : 3<l)
    (hlp : l<p) (hlq : l<q) (htu : u≤t)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u)
    (hs : b*S ≡ d*R [MOD l-1]) (hj : J+S*a ≡ R*c [MOD l-1])
    (he : e ≡ t-u [MOD l-1]) :
    ∃ x : ℕ, 0<x ∧ x+1<l ∧
      let y := (3^e*(x+1)^u+(l-1))%l
      0<y ∧ y^R ≡ 2^J*x^S [MOD l] := by
  let X := 2^a*p^b
  let Y := 2^c*p^d
  have hn2 : ¬l ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hn3 : ¬l ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) h3
  have hnp : ¬l ∣ p := fun h => hlp.ne ((Nat.prime_dvd_prime_iff_eq hl hp).mp h)
  have hx : ¬l ∣ X := by
    intro h
    rcases hl.dvd_mul.mp h with h|h
    · exact hn2 (hl.dvd_of_dvd_pow h)
    · exact hnp (hl.dvd_of_dvd_pow h)
  have hy : ¬l ∣ Y := by
    intro h
    rcases hl.dvd_mul.mp h with h|h
    · exact hn2 (hl.dvd_of_dvd_pow h)
    · exact hnp (hl.dvd_of_dvd_pow h)
  have hx1 : ¬l ∣ X+1 := by
    change ¬l ∣ 2^a*p^b+1
    rw [H1]
    intro h
    rcases hl.dvd_mul.mp h with h|h
    · exact hn3 h
    · exact hlq.ne ((Nat.prime_dvd_prime_iff_eq hl hq).mp h)
  have link : 3^(t-u)*(X+1)^u = Y+1 := by
    unfold X Y
    rw [H1,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel htu,H2]
  let x := X%l
  have hx0 : 0<x := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hx)
  have hxlt : x+1<l := by
    have hu := Nat.mod_lt X hl.pos
    change X%l+1<l
    by_contra! hh
    apply hx1
    have hu' := (Nat.mod_modEq X l).add_right 1
    rw [show X%l+1=l by omega] at hu'
    exact Nat.modEq_zero_iff_dvd.mp (hu'.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  let y := (3^e*(x+1)^u+(l-1))%l
  have hY : y ≡ Y [MOD l] := by
    have h := ((powerResidue hl hn3 he).mul (((Nat.mod_modEq X l).add_right 1).pow u)).add_right (l-1)
    rw [link,show Y+1+(l-1)=l+Y by omega] at h
    exact (Nat.mod_modEq _ l).trans (h.trans (by simp [Nat.ModEq]))
  have hy0 : 0<y := Nat.pos_of_ne_zero (fun hh => hy ((hY.dvd_iff (dvd_refl l)).mp (by simp [hh])))
  have elim : 2^(R*c)*X^S ≡ 2^(S*a)*Y^R [MOD l] := by
    unfold X Y
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
      ←mul_assoc,←mul_assoc,←pow_add,←pow_add,show R*c+a*S=S*a+c*R by ring]
    exact (powerResidue hl hnp hs).mul_left _
  have hleft := (powerResidue hl hn2 hj).mul ((Nat.mod_modEq X l).pow S)
  have hright := (hY.pow R).mul_left (2^(S*a))
  have final := hright.trans (elim.symm.trans hleft.symm)
  rw [pow_add,show 2^J*2^(S*a)*(x^S)=2^(S*a)*(2^J*x^S) by ring] at final
  exact ⟨x,hx0,hxlt,hy0,Nat.ModEq.cancel_left_of_coprime
    ((hl.coprime_iff_not_dvd.mpr hn2).pow_right _).gcd_eq_one final⟩

end Erdos850.N44
#print axioms Erdos850.N44.slopeUnique
#print axioms Erdos850.N44.chart
#print axioms Erdos850.N44.projLocal
