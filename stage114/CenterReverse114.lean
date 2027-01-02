import RowsReverse114

/-! All divisors of the product of the two outer numerators. The factor
2n+d in the reverse defect can be dropped on the entire part away from 3. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2000000

theorem centerReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {m : ℕ} (hm : m∣num112 x y 0*num112 x y 2) :
    let n := num112 x y 1
    let d := den112 x y 1
    u*((n-d)*(2*n+d)) ≡ (2*u+v)*n^2 [MOD m] ∧
    ((n-d)*(2*n+d)).gcd m=(2*u+v).gcd m ∧
    (¬3∣m → (n-d).gcd m=(2*u+v).gcd m) := by
  intro n d
  have aux (i : ℕ) (hi : i=0 ∨ i=2) :
      u*((n-d)*(2*n+d)) ≡ (2*u+v)*n^2 [MOD num112 x y i] := by
    have h1 : i≠1 := by omega
    simpa only [n,d,formReverse114,h1,↓reduceIte,zero_mul,add_zero] using
      (rowsReverse114 hx hxy hs hu hv hc he (by omega : i≤2)
        (by decide : 1≤2) h1 (dvd_refl _)).1
  have hco := (separate112 hx hxy hs (by decide : 0≤2) (by decide : 2≤2) (by decide)).1
  have h := ((Nat.modEq_and_modEq_iff_modEq_mul hco).mp
    ⟨aux 0 (Or.inl rfl),aux 2 (Or.inr rfl)⟩).of_dvd hm
  have hu' := ((unitReverse114 hx hxy hs hu hv hc he (by decide : 0≤2)).mul_right
    (unitReverse114 hx hxy hs hu hv hc he (by decide : 2≤2))).of_dvd_right hm
  have hn : n.Coprime m := ((separate112 hx hxy hs (by decide : 1≤2)
    (by decide : 0≤2) (by decide)).1.mul_right (separate112 hx hxy hs (by decide : 1≤2)
      (by decide : 2≤2) (by decide)).1).of_dvd_right hm
  have hh : ((n-d)*(2*n+d)).gcd m=(2*u+v).gcd m := by
    simpa only [zero_mul,add_zero,Nat.sub_zero,Nat.zero_sub] using
      gcdReverse114 (a:=0) hu' (hn.pow_left 2) (F:=(n-d)*(2*n+d)) (b:=2*u+v) (by simpa using h)
  refine ⟨h,hh,?_⟩
  intro hm3
  have hcop : (2*n+d).Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpm
    have ha (i : ℕ) (hi : i=0 ∨ i=2) (hpi : p∣num112 x y i) : n ≡ d [MOD p] := by
      obtain ⟨hpX,hpY,_⟩ := support112 hx hxy hs hu hv hc he (by omega : i≤2) hp hpi
      have hp1 : ¬p∣x+1 := by
        intro h1
        apply hp.not_dvd_one
        rcases hi with rfl|rfl
        · simpa using Nat.dvd_sub h1 hpX
        simpa using Nat.dvd_sub hpX h1
      have hxyi : y+1 ≡ x+1 [MOD p] := by
        apply Nat.ModEq.symm
        rw [Nat.modEq_iff_dvd' (by omega : x+1≤y+1),show y+1-(x+1)=y+i-(x+i) by omega]
        exact Nat.dvd_sub hpY hpX
      apply Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hp1)
      obtain ⟨_,_,_,_,_,_,he1,_⟩ := row112 hx hxy hs hu hv hc he (i:=1) (by decide)
      unfold n d
      rw [he1]
      exact hxyi.mul_right _
    have hnd := (hp.dvd_mul.mp (hpm.trans hm)).elim (ha 0 (Or.inl rfl)) (ha 2 (Or.inr rfl))
    have h3 : p∣3*n := by
      rw [show 3*n=2*n+n by omega]
      exact ((hnd.add_left (2*n)).dvd_iff (dvd_refl _)).mpr hpd
    have hpn : ¬p∣n := fun h' => hp.not_dvd_one
      (by simpa only [hn.gcd_eq_one] using Nat.dvd_gcd h' hpm)
    have hpeq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      ((hp.dvd_mul.mp h3).resolve_right hpn)
    exact hm3 (hpeq ▸ hpm)
  rw [←hh,hcop.gcd_mul_right_cancel]

end Stage114
