import Solo93
import Grid92
namespace Stage93
open Stage90 Stage91 Stage92
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

private def rejects (E e b k m : ℕ) : Bool :=
  b*m > 7573500*E^3 || b*m+1 < 2^27 ||
    (E*(b*m+1)^5 % (e*b^5*k+1) != 0 && E*(b*m-1)^5 % (e*b^5*k-1) != 0)

/-- Include another copy of a prime, or discard that prime and continue.
    Failure to finish in the allowed depth rejects the entire certificate. -/
private def check (E e b k : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | _+1, [], m => rejects E e b k m
  | n+1, p::ps, m =>
    (7573500*E^3 < b*m) || (check E e b k n ps m && check E e b k n (p::ps) (m*p))

private def screen (E e b k : ℕ) : Bool :=
  e*b^5*k+1 < 2^54 ||
    let ps := k.primeFactorsList.dedup.reverse
    check E e b k 80 ps ps.prod

private theorem checkSound {E e b k f m z : ℕ} {ps : List ℕ}
    (hz : 0 < z) (hu : b*(m*z) ≤ 7573500*E^3)
    (hs : ∀ q : ℕ, q.Prime → q ∣ z → q ∈ ps)
    (hc : check E e b k f ps m = true) : rejects E e b k (m*z) = true := by
  induction f generalizing m z ps with
  | zero => simp [check] at hc
  | succ f ih =>
    cases ps with
    | nil =>
      have h : z = 1 := by
        by_contra hn
        obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
        exact List.not_mem_nil (hs q hq hd)
      rw [h, mul_one]
      exact hc
    | cons p ps =>
      have hm : b*m ≤ 7573500*E^3 :=
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hz)).trans hu
      simp only [check,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hc
      have hh := hc.resolve_left (not_lt.mpr hm)
      by_cases hp : p ∣ z
      · obtain ⟨w,rfl⟩ := hp
        rw [←mul_assoc m] at hu ⊢
        exact ih (Nat.pos_of_mul_pos_left hz) hu
          (fun q hq h => hs q hq (dvd_mul_of_dvd_right h p)) hh.2
      · exact ih hz hu (fun q hq h =>
          (List.mem_cons.mp (hs q hq h)).resolve_left (by rintro rfl; contradiction)) hh.1

private theorem screenBound {E e b m k : ℕ} (hc : screen E e b k = true) (hk : 0 < k) (hm : 0 < m)
    (hkL : 2^54 ≤ e*b^5*k+1)
    (hmL : 2^27 ≤ b*m+1) (hmU : b*m ≤ 7573500*E^3)
    (hkm : k ∣ m^5) (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ k) :
    ¬ (e*b^5*k+1 ∣ E*(b*m+1)^5 ∨ e*b^5*k-1 ∣ E*(b*m-1)^5) := by
  simp only [screen,Bool.or_eq_true,decide_eq_true_eq] at hc
  have hsub := Nat.primeFactors_mono hkm (by positivity)
  rw [Nat.primeFactors_pow m (by decide : 5 ≠ 0)] at hsub
  let ps := k.primeFactorsList.dedup.reverse
  have hps : ps.toFinset = k.primeFactors := by
    ext p
    simp [ps,Nat.mem_primeFactorsList hk.ne',Nat.mem_primeFactors,hk.ne']
  have hd : ps.prod ∣ m := by
    have hp : ps.Nodup := by simp [ps,List.nodup_dedup]
    have hprod : (∏ p ∈ k.primeFactors, p) = ps.prod := by
      rw [←hps,List.prod_toFinset _ hp]
      simp
    rw [←hprod]
    exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd m)
  obtain ⟨z,hz⟩ := hd
  have hz0 : 0 < z := Nat.pos_of_mul_pos_left (show 0 < ps.prod*z by rw [←hz];exact hm)
  have f : ∀ p : ℕ, p.Prime → p ∣ z → p ∈ ps := by
    intro p hp h
    rw [←List.mem_toFinset,hps,Nat.mem_primeFactors]
    exact ⟨hp,hs p hp (by rw [hz];exact dvd_mul_of_dvd_right h _),hk.ne'⟩
  have H := checkSound hz0 (by rw [←hz];exact hmU) f (hc.resolve_left (not_lt.mpr hkL))
  rw [←hz] at H
  simp only [rejects,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,bne_iff_ne] at H
  simp only [Nat.dvd_iff_mod_eq_zero,not_or]
  exact H.resolve_left (not_or.mpr ⟨not_lt.mpr hmU,not_lt.mpr hmL⟩)

/-- A proposed CRT representative. The table validates all congruences
    and the range of the representative before using it. -/
private def proposed (u v w : ℕ) :=
  let U := u^16
  let V := v^16
  let W := w^16
  let T := U*V*W
  (T - (U*W*longCandidate (U*W) V + 2*(U*V)*longCandidate (U*V) W)%T)%T

private def pick (u v w : ℕ) :=
  if v≤u ∧ w≤u then 0 else if w≤v then 1 else 2

private def slot (u v w i : ℕ) := if i=0 then u else if i=1 then v else w

private def testBox (u v w y : ℕ) :=
  let E := u*v*w
  let i := pick u v w
  let e := slot u v w i
  decide (y+1 < 2^54) || decide (7573500^2*E^6 ≤ y+1) ||
    screen E e (e^3) ((y+i)/e^16)

private def cellBox (u v w : ℕ) : Bool :=
  let E := u*v*w
  let R := proposed u v w
  decide (E<7) || u.gcd v != 1 || (u*v).gcd w != 1 ||
    (decide (R<E^16) && R%u^16 == 0 && (R+1)%v^16 == 0 && (R+2)%w^16 == 0 &&
     (List.range (7573500^2*E^6 / E^16+1)).all fun n => testBox u v w (R+E^16*n))

private def boxes : Bool :=
  (List.range' 1 23).all fun u => (List.range' 1 23).all fun v =>
    (List.range' 1 23).all (cellBox u v)

private theorem checkedBoxes : boxes = true := by native_decide

private theorem recover {u v w y : ℕ} (hu : 1≤u ∧ u≤23)
    (hv : 1≤v ∧ v≤23) (hw : 1≤w ∧ w≤23)
    (huv : u.Coprime v) (hw' : (u*v).Coprime w)
    (h0 : u^16∣y) (h1 : v^16∣y+1) (h2 : w^16∣y+2)
    (he : 7 ≤ u*v*w) (hy : y+1 < 7573500^2*(u*v*w)^6) :
    testBox u v w y = true := by
  have mem (n : ℕ) (hn : 1≤n ∧ n≤23) : n ∈ List.range' 1 23 :=
    List.mem_range'.mpr ⟨n-1,by omega,by omega⟩
  have t := List.all_eq_true.mp checkedBoxes u (mem _ hu)
  have f := List.all_eq_true.mp (List.all_eq_true.mp t v (mem _ hv)) w (mem _ hw)
  have ha : u.gcd v = 1 := huv
  have hb : (u*v).gcd w = 1 := hw'
  simp only [cellBox,ha,hb,bne_self_eq_false, Bool.or_false,Bool.or_eq_true,
    decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at f
  obtain ⟨⟨⟨⟨hr,hu0⟩,hv0⟩,hw0⟩,hall⟩ := f.resolve_left (not_lt.mpr he)
  let R := proposed u v w
  have hu' : y ≡ R [MOD u^16] := (Nat.modEq_zero_iff_dvd.mpr h0).trans
    (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hu0)).symm
  have hv' : y ≡ R [MOD v^16] := Nat.ModEq.add_right_cancel' 1
    ((Nat.modEq_zero_iff_dvd.mpr h1).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hv0)).symm)
  have hw0' : y ≡ R [MOD w^16] := Nat.ModEq.add_right_cancel' 2
    ((Nat.modEq_zero_iff_dvd.mpr h2).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hw0)).symm)
  have hc : y ≡ R [MOD (u*v*w)^16] := by
    rw [mul_pow]
    apply (Nat.modEq_and_modEq_iff_modEq_mul (hw'.pow 16 16)).mp
    rw [mul_pow]
    exact ⟨(Nat.modEq_and_modEq_iff_modEq_mul (huv.pow 16 16)).mp ⟨hu',hv'⟩,hw0'⟩
  have hrem : y%(u*v*w)^16 = R := by
    unfold Nat.ModEq at hc
    exact hc.trans (Nat.mod_eq_of_lt hr)
  have heq : R+(u*v*w)^16*(y/(u*v*w)^16)=y := by
    rw [←hrem]; exact Nat.mod_add_div _ _
  have hm : y/(u*v*w)^16 ≤ 7573500^2*(u*v*w)^6 / (u*v*w)^16 :=
    Nat.div_le_div_right (by omega)
  have res := List.all_eq_true.mp hall (y/(u*v*w)^16) (List.mem_range.mpr (by omega))
  rw [←heq]
  exact res

private theorem eliminate {x y E e i : ℕ}
    (ht : screen E e (e^3) ((y+i)/e^16) = true)
    (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (he : excess90 x y = E) (hi : i≤2) (hei : upperPart90 (x+i) (y+i)=e)
    (he0 : 0 < e) (hd : e^16 ∣ y+i) : False := by
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.mul_div_cancel_left _ (by positivity : 0 < e^16)] at ht
  have hk' : y+i = e*(e^3)^5*k := by rw [hk]; ring
  obtain ⟨m,hm,hkm,hpm⟩ := cofactor93 he0 (pow_pos he0 3)
    (pow_dvd_pow _ (by decide : 3≤4)) (hs i hi) hei hk'
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < e^16*k by rw [←hk];omega)
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (show 0 < e^3*m by rw [←hm];omega)
  have hu := upperSquare91 (by omega) hxy hY (hs 0 (by decide) 2 Nat.prime_two).mpr
  rw [he] at hu
  have hX : x+1 < 7573500*E^3 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul]
    exact hY.trans_lt hu
  have hl := (Nat.pow_le_pow_left hx 2).trans hY
  apply screenBound ht hk0 hm0 (by omega) (by omega) (by omega) hkm hpm
  have h := (common91 (x:=x) (by omega : 0 < y)).2
  rw [he] at h
  rw [←hm,←hk']
  by_cases hz : i = 0
  · left
    subst i
    exact h 1 (by decide)
  right
  rw [show y+i-1 = y+(i-1) by omega,show x+i-1 = x+(i-1) by omega]
  exact h (i-1) (by omega)

/-- The three local excesses fix one CRT class. For total excess
    at least seven, no indexed cofactor can pass the neighbor test. -/
theorem box93 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hm : ∀ i : ℕ, i≤2 → upperPart90 (x+i) (y+i) ≤ 23)
    (hD : ∀ i : ℕ, i≤2 → (upperPart90 (x+i) (y+i))^16 ∣ y+i) :
    excess90 x y ≤ 6 := by
  by_contra! h
  have hp : 2∣y → 2∣x := (hs 0 (by decide) 2 Nat.prime_two).mpr
  have ht := upperSquare91 (by omega) hxy hY hp
  have he := excessProduct91 hp
  rw [he] at h ht
  let u := upperPart90 x y
  let v := upperPart90 (x+1) (y+1)
  let w := upperPart90 (x+2) (y+2)
  have pos (i : ℕ) (hi : i≤2) : 1 ≤ upperPart90 (x+i) (y+i) :=
    Nat.pos_of_dvd_of_pos (upperDvd91 _ _) (by omega)
  have hh := recover (u:=u) (v:=v) (w:=w) (y:=y)
    ⟨pos 0 (by decide),hm 0 (by decide)⟩ ⟨pos 1 (by decide),hm 1 (by decide)⟩
    ⟨pos 2 (by decide),hm 2 (by decide)⟩ (adjacent91 _ _)
    ((endpoints91 hp).mul_left (adjacent91 (x+1) (y+1)))
    (hD 0 (by decide)) (hD 1 (by decide)) (hD 2 (by decide)) h ht
  have hl := (Nat.pow_le_pow_left hx 2).trans hY
  have hi : pick u v w ≤ 2 := by unfold pick; split_ifs <;> decide
  have hi' : upperPart90 (x+pick u v w) (y+pick u v w) = slot u v w (pick u v w) := by
    generalize pick u v w = i at hi ⊢
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> rfl
  simp only [testBox,Bool.or_eq_true,decide_eq_true_eq] at hh
  have hsc := hh.resolve_left (not_or.mpr ⟨not_lt.mpr hl,not_le.mpr ht⟩)
  rw [←hi'] at hsc
  exact eliminate hsc hx hxy hY hs he hi rfl (pos _ hi) (hD _ hi)

end Stage93
#print axioms Stage93.box93
