import Even91

/-! Local restrictions on the quotient for total excess six. -/
namespace Stage94
open Stage90 Stage91
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem combineSix {x y k q t : ℤ} (hy : y ≠ 0) (hk : 6*x^5 = y*k)
    (A B C D : ℤ)
    (he : q*(y*t)^3 = 4*6^3*(x^15*A + x^10*y*B + x^5*y^2*C + y^3*D)) :
    q*t^3 = 4*(k^3*A + 6*k^2*B + 6^2*k*C + 6^3*D) := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hy)
  calc
    _ = q*(y*t)^3 := by ring
    _ = _ := he
    _ = 4*((6*x^5)^3*A + 6*(6*x^5)^2*y*B + 6^2*(6*x^5)*y^2*C + 6^3*y^3*D) := by ring
    _ = _ := by rw [hk]; ring

private def leftSix (x y k q : ℤ) := q*((y+1)*(y+2))^3 - 4*(
    k^3*(-13*x^2 - 221*x - 748) +
    6*k^2*(-6460*x^4 - 61880*x^3 - 198016*x^2 - 334152*x - 233376) +
    6^2*k*(14280*x^8 + 185640*x^7 + 897260*x^6 + 3014440*x^5 + 8070920*x^4 + 18378360*x^3 + 31155696*x^2 + 32078592*x + 16039296) +
    6^3*(437580*x^10 - 364650*x^9*y + 2917200*x^9 - 3281850*x^8*y + 8848840*x^8 - 15315300*x^7*y + 9529520*x^7 + 1392300*x^6*y^2 - 38984400*x^6*y - 13242320*x^6 + 8353800*x^5*y^2 - 51484160*x^5*y - 46781280*x^5 + 20420400*x^4*y^2 - 27227200*x^4*y - 49008960*x^4 + 994500*x^3*y^3 + 31956600*x^3*y^2 + 22824880*x^3*y - 8592480*x^3 - 2065500*x^2*y^4 - 11475000*x^2*y^3 - 3801200*x^2*y^2 + 4479840*x^2*y - 1233792*x^2 + 1893375*x*y^5 + 11016000*x*y^4 + 23470200*x*y^3 + 29158400*x*y^2 + 19408560*x*y + 4582656*x + 1893375*y^5 + 12489000*y^4 + 31792200*y^3 + 40178080*y^2 + 25161840*y + 6179328))

private theorem leftEq {x y k q : ℤ} (hy : y ≠ 0) (hk : 6*x^5 = y*k)
    (he : q*(y*((y+1)*(y+2)))^3 = 4*6^3*growthForm90 (x+1) (y+1)) :
    leftSix x y k q = 0 := by
  unfold leftSix
  apply sub_eq_zero.mpr
  apply combineSix hy hk
  rw [he]
  unfold growthForm90
  ring

private def centerSix (x y k q : ℤ) := q*((y-1)*(y+1))^3 - 4*(
    k^3*(1020 - 13*x^2) +
    6*k^2*(-6460*x^4 + 18564*x^2 + 291720) +
    6^2*k*(14280*x^8 - 216580*x^6 - 1166880*x^4 - 350064*x^2) +
    6^3*(437580*x^10 - 364650*x^9*y + 2285140*x^8 - 2187900*x^7*y + 1392300*x^6*y^2 + 742560*x^6 - 1361360*x^5*y - 464100*x^4*y^2 + 1113840*x^4 + 994500*x^3*y^3 - 1219920*x^3*y - 2065500*x^2*y^4 + 3573400*x^2*y^2 - 1454112*x^2 + 1893375*x*y^5 - 3610800*x*y^3 + 1709520*x*y - 592500*y^4 + 1163280*y^2 - 570240))

private theorem centerEq {x y k q : ℤ} (hy : y ≠ 0) (hk : 6*x^5 = y*k)
    (he : q*(y*((y-1)*(y+1)))^3 = 4*6^3*growthForm90 x y) :
    centerSix x y k q = 0 := by
  unfold centerSix
  apply sub_eq_zero.mpr
  apply combineSix hy hk
  rw [he]
  unfold growthForm90
  ring

private theorem parityEndSix {x y k q : ℤ} (hx : 8∣x) (hy : 32∣y)
    (h : leftSix x y k q = 0) (hq : 1 ≤ q ∧ q ≤ 12) :
    q=2 ∨ q=6 ∨ q=10 := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  by_cases hk : 2∣k
  · obtain ⟨c,rfl⟩ := hk
    have hd : (128:ℤ) ∣ 8*q := by
      refine ⟨3171473644584960*a^10 - 10571578815283200*a^9*b + 2642894703820800*a^9 - 11893026167193600*a^8*b + 539051950080*a^8*c + 1002097575198720*a^8 - 6937598597529600*a^7*b + 875959418880*a^7*c + 134897750507520*a^7 + 2522763126374400*a^6*b^2 - 2207417735577600*a^6*b + 529225482240*a^6*c - 23431914455040*a^6 + 1892072344780800*a^5*b^2 - 364399118254080*a^5*b + 222248632320*a^5*c - 10347270635520*a^5 + 578133216460800*a^4*b^2 - 24088884019200*a^4*b - 19845120*a^4*c^2 + 74381598720*a^4*c - 1354999726080*a^4 + 112623353856000*a^3*b^3 + 113092617830400*a^3*b^2 + 2524249128960*a^3*b - 23761920*a^3*c^2 + 21171870720*a^3*c - 29695610880*a^3 - 935640170496000*a^2*b^4 - 162437529600000*a^2*b^3 - 1681529241600*a^2*b^2 + 61929308160*a^2*b - 208*a^2*c^3 - 9504768*a^2*c^2 + 4486420224*a^2*c - 532998144*a^2 + 3430680625152000*a*b^5 + 623760113664000*a*b^4 + 41529861734400*a*b^3 + 1612342886400*a*b^2 + 33537991680*a*b - 442*a*c^3 - 2004912*a*c^2 + 577414656*a*c + 247463424*a - 8388608*b^6*q - 2359296*b^5*q + 428835078144000*b^5 - 270336*b^4*q + 88395743232000*b^4 - 16128*b^3*q + 7031925964800*b^3 - 528*b^2*q + 277710888960*b^2 - 9*b*q + 5434957440*b - 187*c^3 - 175032*c^2 + 36088416*c + 41710464, ?_⟩
      calc
        _ = (8*q) - (
              leftSix (8*a) (32*b) (2*c) q) := by rw [h,sub_zero]
        _ = _ := by unfold leftSix; ring
    omega
  obtain ⟨c,hc⟩ : ∃ c : ℤ, k=2*c+1 := ⟨k/2, by omega⟩
  rw [hc] at h
  have hd : (32:ℤ) ∣ 8*q+16 := by
    refine ⟨12685894578339840*a^10 - 42286315261132800*a^9*b + 10571578815283200*a^9 - 47572104668774400*a^8*b + 2156207800320*a^8*c + 4009468404695040*a^8 - 27750394390118400*a^7*b + 3503837675520*a^7*c + 541342920867840*a^7 + 10091052505497600*a^6*b^2 - 8829670942310400*a^6*b + 2116901928960*a^6*c - 92669206855680*a^6 + 7568289379123200*a^5*b^2 - 1457596473016320*a^5*b + 888994529280*a^5*c - 40944585277440*a^5 + 2312532865843200*a^4*b^2 - 96355536076800*a^4*b - 79380480*a^4*c^2 + 297447014400*a^4*c - 5271255552000*a^4 + 450493415424000*a^3*b^3 + 452370471321600*a^3*b^2 + 10096996515840*a^3*b - 95047680*a^3*c^2 + 84592435200*a^3*c - 76462464000*a^3 - 3742560681984000*a^2*b^4 - 649750118400000*a^2*b^3 - 6726116966400*a^2*b^2 + 247717232640*a^2*b - 832*a^2*c^3 - 38020320*a^2*c^2 + 17907661200*a^2*c + 6831343000*a^2 + 13722722500608000*a*b^5 + 2495040454656000*a*b^4 + 166119446937600*a*b^3 + 6449371545600*a*b^2 + 134151966720*a*b - 1768*a*c^3 - 8022300*a*c^2 + 2301637650*a*c + 2142677875*a - 33554432*b^6*q - 9437184*b^5*q + 1715340312576000*b^5 - 1081344*b^4*q + 353582972928000*b^4 - 64512*b^3*q + 28127703859200*b^3 - 2112*b^2*q + 1110843555840*b^2 - 36*b*q + 21739829760*b - 748*c^3 - 701250*c^2 + 143652975*c + 238843563, ?_⟩
    calc
      _ = (8*q+16) - (
            leftSix (8*a) (32*b) (2*c + 1) q) := by rw [h,sub_zero]
      _ = _ := by unfold leftSix; ring
  omega

private theorem parityMidSix {x y k q : ℤ} (hx : 8∣x) (hy : 32∣y)
    (h : centerSix x y k q = 0) (hq : 1 ≤ q ∧ q ≤ 12) : False := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have hd : (16:ℤ) ∣ -q := by
    refine ⟨25371789156679680*a^10 - 84572630522265600*a^9*b + 2156207800320*a^8*k + 2070267517992960*a^8 - 7928684111462400*a^7*b + 20182105010995200*a^6*b^2 - 510976327680*a^6*k + 10511513026560*a^6 - 77084428861440*a^5*b - 105115130265600*a^4*b^2 - 39690240*a^4*k^2 - 43015864320*a^4*k + 246363586560*a^4 + 900986830848000*a^3*b^3 - 1079307141120*a^3*b - 7485121363968000*a^2*b^4 + 12646062489600*a^2*b^2 - 208*a^2*k^3 + 1782144*a^2*k^2 - 201636864*a^2*k - 5025411072*a^2 + 27445445001216000*a*b^5 - 51113675980800*a*b^3 + 23632404480*a*b - 67108864*b^6*q + 196608*b^4*q - 33549189120000*b^4 - 192*b^2*q + 64324730880*b^2 + 255*k^3 + 437580*k^2 - 30792960, ?_⟩
    calc
      _ = (-q) - (
            centerSix (8*a) (32*b) (k) q) := by rw [h,sub_zero]
      _ = _ := by unfold centerSix; ring
  omega

private theorem triEndSix {x y k q : ℤ} (hx : 9∣x) (hy : 9∣y)
    (h : leftSix x y k q = 0) (hq : q=2 ∨ q=6 ∨ q=10) : False := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have hd : (9:ℤ) ∣ 8*q + 4*k^3 := by
    refine ⟨146471723346199680*a^10 - 122059769455166400*a^9*b + 108497572849036800*a^9 - 122059769455166400*a^8*b + 9835314814080*a^8*k + 36567700478749440*a^8 - 63290250828604800*a^7*b + 14206565842560*a^7*k + 4375622279508480*a^7 + 5753659166236800*a^6*b^2 - 17900272961625600*a^6*b + 7629452026560*a^6*k - 675601131179520*a^6 + 3835772777491200*a^5*b^2 - 2626636173557760*a^5*b + 2847994680960*a^5*k - 265189229061120*a^5 + 1041814828454400*a^4*b^2 - 154342937548800*a^4*b - 113024160*a^4*k^2 + 847252897920*a^4*k - 30868587509760*a^4 + 50737735152000*a^3*b^3 + 181152506246400*a^3*b^2 + 14376387617280*a^3*b - 120294720*a^3*k^2 + 214365191040*a^3*k - 601336120320*a^3 - 105378373008000*a^2*b^4 - 65048378400000*a^2*b^3 - 2394208627200*a^2*b^2 + 313517122560*a^2*b - 468*a^2*k^3 - 42771456*a^2*k^2 + 40377782016*a^2*k - 9593966592*a^2 + 96596841924000*a*b^5 + 62446443264000*a*b^4 + 14782846291200*a*b^3 + 2040621465600*a*b^2 + 150920962560*a*b - 884*a*k^3 - 8019648*a*k^2 + 4619317248*a*k + 3959414784*a - 59049*b^6*q - 59049*b^5*q + 10732982436000*b^5 - 24057*b^4*q + 7866271584000*b^4 - 5103*b^3*q + 2224945324800*b^3 - 594*b^2*q + 312424750080*b^2 - 36*b*q + 21739829760*b - 332*k^3 - 622336*k^2 + 256628736*k + 593215488, ?_⟩
    calc
      _ = (8*q + 4*k^3) - (
            leftSix (9*a) (9*b) (k) q) := by rw [h,sub_zero]
      _ = _ := by unfold leftSix; ring

  have m := Int.emod_eq_zero_of_dvd hd
  rw [Int.add_emod, Int.mul_emod 4, show k^3=k*k*k by ring,Int.mul_emod (k*k) k,Int.mul_emod k k] at m
  have hh : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨
      k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
  rcases hh with h|h|h|h|h|h|h|h|h <;> rw [h] at m <;>
    rcases hq with rfl|rfl|rfl <;> revert m <;> decide

private theorem triMidSix {x y k q : ℤ} (hx : 9∣x) (hy : 9∣y)
    (h : centerSix x y k q = 0) (hq : q=2 ∨ q=6 ∨ q=10) : q=6 := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have hd : (3:ℤ) ∣ -q := by
    refine ⟨439415170038599040*a^10 - 366179308365499200*a^9*b + 29505944442240*a^8*k + 28329921799470720*a^8 - 27124393212259200*a^7*b + 17260977498710400*a^6*b^2 - 5524775605440*a^6*k + 113652526740480*a^6 - 208362965690880*a^5*b - 71032829212800*a^4*b^2 - 339072480*a^4*k^2 - 367483184640*a^4*k + 2104676421120*a^4 + 152213205456000*a^3*b^3 - 2305121794560*a^3*b - 316135119024000*a^2*b^4 + 6752182291200*a^2*b^2 - 1404*a^2*k^3 + 12029472*a^2*k^2 - 1361048832*a^2*k - 33921524736*a^2 + 289790525772000*a*b^5 - 6822852134400*a*b^3 + 39879682560*a*b - 177147*b^6*q + 6561*b^4*q - 1119569040000*b^4 - 81*b^2*q + 27136995840*b^2 + 1360*k^3 + 2333760*k^2 - 164229120, ?_⟩
    calc
      _ = (-q) - (
            centerSix (9*a) (9*b) (k) q) := by rw [h,sub_zero]
      _ = _ := by unfold centerSix; ring
  omega


/-- The two endpoint expansions agree after changing both signs at the right. -/
private theorem endsSix {x y i : ℕ} {q : ℤ} (hy : 0<y) (hi : i=0 ∨ i=2)
    (hd : y+i ∣ 6*(x+i)^5)
    (hh : q*((y:ℤ)*(y+1)*(y+2))^3 = 4*6^3*growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)) :
    ∃ a b k : ℤ, leftSix a b k q = 0 ∧
      (∀ d : ℕ, d∣x+i → (d:ℤ)∣a) ∧ (∀ d : ℕ, d∣y+i → (d:ℤ)∣b) := by
  obtain ⟨k,hk⟩ := hd
  have he : 6*((x:ℤ)+i)^5 = ((y:ℤ)+i)*k := by exact_mod_cast hk
  rcases hi with rfl|rfl
  · refine ⟨x,y,k,?_,fun d h => by exact_mod_cast h,fun d h => by exact_mod_cast h⟩
    apply leftEq (by omega) (by simpa using he)
    rw [← hh]
    ring
  refine ⟨-((x:ℤ)+2),-((y:ℤ)+2),k,?_,fun d h => dvd_neg.mpr (by exact_mod_cast h),
    fun d h => dvd_neg.mpr (by exact_mod_cast h)⟩
  push_cast at he
  have hn : 6*(-((x:ℤ)+2))^5 = -((y:ℤ)+2)*k := by rw [neg_mul, ←he]; ring
  apply leftEq (by omega) hn
  have hp : growthForm90 (-((x:ℤ)+2)+1) (-((y:ℤ)+2)+1) =
      -growthForm90 ((x:ℤ)+1) ((y:ℤ)+1) := by unfold growthForm90; ring
  rw [hp, mul_neg, ←hh]
  ring

private theorem midSix {x y : ℕ} {q : ℤ} (hd : y+1 ∣ 6*(x+1)^5)
    (hh : q*((y:ℤ)*(y+1)*(y+2))^3 = 4*6^3*growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)) :
    ∃ k : ℤ, centerSix ((x:ℤ)+1) ((y:ℤ)+1) k q = 0 := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,centerEq (by omega) (by exact_mod_cast hk) ?_⟩
  rw [← hh]
  ring

/-- At excess six, the position with 2^16 is an endpoint. -/
theorem twoPlace94 {x y i : ℕ} {q : ℤ} (hy : 0<y) (hi : i≤2)
    (hd : y+i ∣ 6*(x+i)^5) (ha : 8∣x+i) (hb : 32∣y+i)
    (hh : q*((y:ℤ)*(y+1)*(y+2))^3 = 4*6^3*growthForm90 ((x:ℤ)+1) ((y:ℤ)+1))
    (hq : 1 ≤ q ∧ q ≤ 12) : (i=0 ∨ i=2) ∧ (q=2 ∨ q=6 ∨ q=10) := by
  by_cases hm : i=1
  · subst i
    obtain ⟨k,hk⟩ := midSix hd hh
    exact (parityMidSix (by exact_mod_cast ha) (by exact_mod_cast hb) hk hq).elim
  have ht : i=0 ∨ i=2 := by omega
  obtain ⟨a,b,k,hk,hx',hy'⟩ := endsSix hy ht hd hh
  exact ⟨ht,parityEndSix (hx' 8 ha) (hy' 32 hb) hk hq⟩

/-- The 3^16 must be central. Only quotient six is compatible with both primes. -/
theorem threePlace94 {x y i : ℕ} {q : ℤ} (hy : 0<y) (hi : i≤2)
    (hd : y+i ∣ 6*(x+i)^5) (ha : 9∣x+i) (hb : 9∣y+i)
    (hh : q*((y:ℤ)*(y+1)*(y+2))^3 = 4*6^3*growthForm90 ((x:ℤ)+1) ((y:ℤ)+1))
    (hq : q=2 ∨ q=6 ∨ q=10) : i=1 ∧ q=6 := by
  by_cases hm : i=1
  · subst i
    obtain ⟨k,hk⟩ := midSix hd hh
    exact ⟨rfl,triMidSix (by exact_mod_cast ha) (by exact_mod_cast hb) hk hq⟩
  obtain ⟨a,b,k,hk,hx',hy'⟩ := endsSix hy (by omega : i=0 ∨ i=2) hd hh
  exact (triEndSix (hx' 9 ha) (hy' 9 hb) hk hq).elim

end Stage94
#print axioms Stage94.twoPlace94
#print axioms Stage94.threePlace94
