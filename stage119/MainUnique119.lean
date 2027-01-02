import ExpUnique119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

/-- Once the growing supports are fixed, equality of the center at
almost all exterior primes fixes the full lower residue system. -/
theorem mainUnique119 {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hh : centerUnique119 X Y W) (hs : X.S=Y.S)
    {Z T : ℕ → ℕ} (he : periodicData118 (u:=u) (v:=v) X.S X.c X.d Z X.E)
    (ht : periodicData118 (u:=u) (v:=v) Y.S Y.c Y.d T Y.E) :
    ∀ M : ℕ, 0<M → Z M=T M := by
  intro M hm
  let N := 2*u*M
  have hn : 0<N := Nat.mul_pos (Nat.mul_pos (by decide) hu) hm
  have ha (i : Fin 3) : valUnique119 X N i ≡ poly112 (T N) u v i.val [MOD N] :=
    (allUnique119 hv hc hne hP hd hw hh hs he N hn i).trans (imageProfile118 hP ht _ hn i)
  have h1 := differenceProfile118 (ha 0) (ha 2)
  have h2 := differenceProfile118 (imageProfile118 hP he N hn 0) (imageProfile118 hP he N hn 2)
  have h3 := Nat.ModEq.add_right_cancel' _ (h2.trans h1.symm)
  have h4 : Z N ≡ T N [MOD M] :=
    Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.mul_left_cancel'
      (Nat.mul_pos (by decide : 0<2) hu).ne' h3)
  have h5 := (he.1.2 M N hm hn (dvd_mul_left _ _)).symm.trans
    (h4.trans (ht.1.2 M N hm hn (dvd_mul_left _ _)))
  unfold Nat.ModEq at h5
  rwa [Nat.mod_eq_of_lt (he.1.1 M hm),Nat.mod_eq_of_lt (ht.1.1 M hm)] at h5

end Stage119
