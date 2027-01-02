import Mathlib.Data.Nat.Prime.Defs

namespace Stage109
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def firstThree109 (n : Nat) (k : Nat) : Nat → Nat :=
  Nat.rec (motive:= fun _ => Nat → Nat) (fun _ => n)
    (fun _ next t => if Nat.ble n (t*t-1) then n else
      if n%t == 0 then t else next (t+1)) k

def factorsThree109 : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, n => if n == 1 then [] else
    let p := firstThree109 n 60 2
    p :: factorsThree109 k (n / p)

def walkThree109 (m r : Nat) (k : Nat) : List Nat → Nat → Bool :=
  Nat.rec (motive:= fun _ => List Nat → Nat → Bool) (fun _ _ => false)
   (fun _ next ps x => match ps with
     | [] => !(Nat.beq (Nat.mod (Nat.mul 3 (Nat.mul x x)) m) r)
     | p::l => next l x && (Nat.ble 102000000 (Nat.mul x p) || next ps (Nat.mul x p))) k

def rowThree109 (i : Nat) : Bool :=
  let m := 10+3*i
  let ps := ((factorsThree109 12 (m-1)).eraseDups).reverse
  walkThree109 (m^3) ((12*m+40*m^2+3) % (m^3)) 40 ps 3

def batchThree109 (a b : Nat) : Bool :=
  (List.range b).all fun i => rowThree109 (a+i)

end Stage109
