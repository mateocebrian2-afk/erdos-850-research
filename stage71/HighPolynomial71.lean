import HalfTail70
namespace Stage71
open Stage70 Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def highScale71 : Nat := 3932160
def highFactor71 : Nat := 58982400
def highCoeff71 (m u j : Nat) : Nat :=
  (match m,u with
  | 4,3 => [3932160,2949120,2580480,2365440,2217600,2106720]
  | 4,5 => [3932160,4915200,5529600,5990400,6364800,6683040]
  | 4,7 => [3932160,6881280,9461760,11827200,14044800,16151520]
  | 4,9 => [3932160,8847360,14376960,20367360,26732160,33415200]
  | 4,11 => [3932160,10813440,20275200,32102400,46147200,62298720]
  | 4,13 => [3932160,12779520,27156480,47523840,74256000,107671200]
  | 4,15 => [3932160,14745600,35020800,67123200,113270400,175569120]
  | 8,3 => [3932160,1474560,1013760,802560,677160,592515]
  | 8,5 => [3932160,2457600,1996800,1747200,1583400,1464645]
  | 8,7 => [3932160,3440640,3225600,3091200,2994600,2919735]
  | 8,9 => [3932160,4423680,4700160,4896000,5049000,5175225]
  | 8,11 => [3932160,5406720,6420480,7223040,7900200,8492715]
  | 8,13 => [3932160,6389760,8386560,10133760,11717160,13181805]
  | 8,15 => [3932160,7372800,10598400,13689600,16684200,19603935]
  | _,_ => []).getD j 0

def highTail71 (m u k : Nat) (x : Int) : Int :=
  ∑ j ∈ range k, (-1:Int)^j*(highCoeff71 m u j:Int)*x^j

theorem highConst71 (m u : Nat) (hm : m=4∨m=8) (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    highCoeff71 m u 0=highScale71 := by
  rcases hm with rfl|rfl <;> rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem highCoeffBound71 (m u j : Nat) (hm : m=4∨m=8)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hj : j<6) :
    0<highCoeff71 m u j ∧ 2*highCoeff71 m u j<970000000000000 := by
  have Htab : ∀ (v : Fin 9) (w : Fin 16) (z : Fin 6), (v.val=4∨v.val=8) →
    (3≤w.val ∧ w.val≤15 ∧ w.val%2=1) →
    0<highCoeff71 v.val w.val z.val ∧ 2*highCoeff71 v.val w.val z.val<970000000000000 := by decide
  exact Htab ⟨m,by omega⟩ ⟨u,by have := hu.2.1; omega⟩ ⟨j,hj⟩ hm ⟨hu.1,hu.2.1,Nat.odd_iff.mp hu.2.2⟩

theorem squareFull4_71 (u : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    ∃ R : Int, (highTail71 4 u 6 x)^2=(highFactor71:Int)*halfTail70 u 6 x+x^6*R := by
  rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨(29466191462400:Int)*x^0 + (-21363897139200:Int)*x^1 + (14884389273600:Int)*x^2 + (-9343724544000:Int)*x^3 + (4438269158400:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(171971444736000:Int)*x^0 + (-150164471808000:Int)*x^1 + (120578844672000:Int)*x^2 + (-85072425984000:Int)*x^3 + (44663023641600:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(627945976627200:Int)*x^0 + (-637864928870400:Int)*x^1 + (579310921728000:Int)*x^2 + (-453689736192000:Int)*x^3 + (260871598310400:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(1774756351180800:Int)*x^0 + (-2049745040179200:Int)*x^1 + (2075767194009600:Int)*x^2 + (-1786520945664000:Int)*x^3 + (1116575591040000:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(4249178446233600:Int)*x^0 + (-5489109762048000:Int)*x^1 + (6129440925696000:Int)*x^2 + (-5749822983168000:Int)*x^3 + (3881130513638400:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(9043551033753600:Int)*x^0 + (-12905802104832000:Int)*x^1 + (15747851298816000:Int)*x^2 + (-15990465254400000:Int)*x^3 + (11593087309440000:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(17616908058624000:Int)*x^0 + (-27503285501952000:Int)*x^1 + (36399705827328000:Int)*x^2 + (-39773568900096000:Int)*x^3 + (30824515897574400:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
theorem squareFull8_71 (u : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) :
    ∃ R : Int, (highTail71 8 u 6 x)^2=(highScale71:Int)*highTail71 4 u 6 x+x^6*R := by
  rcases halfValues70 u hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨(3764455833600:Int)*x^0 + (-2288259072000:Int)*x^1 + (1409603342400:Int)*x^2 + (-802454914800:Int)*x^3 + (351074025225:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(16575197184000:Int)*x^0 + (-11382239232000:Int)*x^1 + (7625211048000:Int)*x^2 + (-4638237786000:Int)*x^3 + (2145184976025:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(48965795020800:Int)*x^0 + (-37349609472000:Int)*x^1 + (27018598824000:Int)*x^2 + (-17486876862000:Int)*x^3 + (8524852470225:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(117220110336000:Int)*x^0 + (-98088579072000:Int)*x^1 + (76168204200000:Int)*x^2 + (-52259422050000:Int)*x^3 + (26782953800625:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(245453923123200:Int)*x^0 + (-223181534822400:Int)*x^1 + (185099600347200:Int)*x^2 + (-134188294086000:Int)*x^3 + (72126208071225:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(467683563110400:Int)*x^0 + (-458577771724800:Int)*x^1 + (404454334939200:Int)*x^2 + (-308906636547600:Int)*x^3 + (173759983058025:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
  · refine ⟨(830128582656000:Int)*x^0 + (-872340738048000:Int)*x^1 + (815102586792000:Int)*x^2 + (-654151944654000:Int)*x^3 + (384314267484225:Int)*x^4,?_⟩
    norm_num [highTail71,highCoeff71,highFactor71,highScale71,halfTail70,halfCoeff70,Finset.sum_range_succ]
    ring
#print axioms Stage71.squareFull4_71
#print axioms Stage71.squareFull8_71
end Stage71
