import Grouped52
namespace Stage52
set_option maxHeartbeats 0
def common17Charts : List Stage50.Chart := [5,7].flatMap (fun u => (List.range 17).map (fun z => (u,12252240,720720,z)))
def group17Targets : List Stage50.Chart := [(5,12252240,720720,11),(5,12252240,720720,5),(5,12252240,720720,6),(5,12252240,720720,13),(5,12252240,720720,7),(5,12252240,720720,1),(7,12252240,720720,10),(5,12252240,720720,10),(5,12252240,720720,16),(5,12252240,720720,8),(7,12252240,720720,1),(5,12252240,720720,9),(5,12252240,720720,14),(5,12252240,720720,15),(5,12252240,720720,3),(5,12252240,720720,2),(7,12252240,720720,5),(7,12252240,720720,14),(7,12252240,720720,2),(5,12252240,720720,0),(7,12252240,720720,0),(7,12252240,720720,15),(7,12252240,720720,7),(5,12252240,720720,4),(7,12252240,720720,9),(7,12252240,720720,13),(7,12252240,720720,8),(7,12252240,720720,16),(7,12252240,720720,4),(7,12252240,720720,12),(5,12252240,720720,12),(7,12252240,720720,6),(7,12252240,720720,3),(7,12252240,720720,11)]
theorem common17Coverage : Stage50.sameSet common17Charts group17Targets=true := by native_decide
/-- The non-growing 17-chart has common A=720720 independently of
    the old root label, whenever the indicated gcd is one. -/
theorem common17Gcd (B : Nat) (h : 720720∣B)
    (hc : Nat.gcd (B/720720) 17=1) :
    Nat.gcd B (720720*17)=720720 := by
  have H := Nat.div_mul_cancel h
  have H' : 720720*(B/720720)=B := by simpa [Nat.mul_comm] using H
  calc
    Nat.gcd B (720720*17) = Nat.gcd (720720*(B/720720)) (720720*17) := congrArg (fun x => Nat.gcd x (720720*17)) H'.symm
    _ = 720720 := by rw [Nat.gcd_mul_left,hc,Nat.mul_one]
end Stage52
#print axioms Stage52.common17Coverage
#print axioms Stage52.common17Gcd
