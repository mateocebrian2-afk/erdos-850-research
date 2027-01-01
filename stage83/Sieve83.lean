import Index83
import FieldData83
import Engine83

namespace Stage83

structure Row83 where
  d : Nat
  r : Nat
  u : Nat

def expand83 (M f : Nat) (x : Row83) : List Row83 :=
  (List.range f).flatMap fun i =>
    (List.range f).flatMap fun j =>
      (List.range f).map fun k =>
        ⟨x.d + M/6*i, x.r + M/6*j, x.u+M*k⟩

/-- Only use a table after verifying its coverage. If a candidate
    generator fails this check, that field imposes no restriction. -/
def prepare83 (A N : Nat) : List Field83 :=
  (data83 N).filterMap fun z =>
    let F := make83 A z.1 z.2
    if z.2%z.1 != 0 && covers83 z.1 F.G then some F else none

def accept83 (N : Nat) (fs : List Field83) (x : Row83) : Bool :=
  x.d%2 == 1 && x.d%3 != 0 && x.u%2 == 0 && x.u%3 != 0 &&
  (N%8 != 0 || x.u%8 != 6) &&
  fs.all (fun F => pass83 F x.d x.r x.u)

/-- Interleave expansion and filtering to avoid storing millions of rows. -/
def step83 (A M f : Nat) (xs : List Row83) : List Row83 :=
  let fs := prepare83 A (M*f)
  xs.flatMap fun x => (expand83 M f x).filter (accept83 (M*f) fs)

def seed83 : List Row83 := (List.range 6).map fun u => ⟨0,0,u⟩

def rows83 (A : Nat) : List Row83 :=
  let s := step83 A 6 6 seed83
  let s := step83 A 36 5 s
  let s := step83 A 180 2 s
  let s := step83 A 360 7 s
  let s := step83 A 2520 2 s
  let s := step83 A 5040 3 s
  let s := step83 A 15120 11 s
  let s := step83 A 166320 2 s
  step83 A 332640 2 s

def empty83 (A : Nat) : Bool := (rows83 A).isEmpty

end Stage83
