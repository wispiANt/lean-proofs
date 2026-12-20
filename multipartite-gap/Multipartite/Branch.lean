module
public import Multipartite.Refute
@[expose] public section
namespace Gap.Four.Fast
open Mask Project

def unpack (n : ℕ) : Code := fun i => n / 9^i.val % 9
def decodeTest (n : ℕ) : Test :=
  (List.range (if n < 1073741824 then 4 else 5)).map fun j =>
    let a := (n >>> (6*j)) % 64
    (⟨a/9%4,by omega⟩, a%9)

def leaf (n : ℕ) := Tree.node (decodeTest n) []
def branch (n : ℕ) (cs : List (ℕ × ℕ × Tree)) :=
  Tree.node (decodeTest n) (cs.map fun (p,x,t) => ((p,unpack x),t))

inductive EndCase where
  | balanced
  | done (t : Tree)
  | more (cs : List (ℕ × Tree))

abbrev Data := List (ℕ × List (ℕ × EndCase))

def coverBits {α : Type} (m : ℕ) (xs : List (ℕ × α)) (skip : ℕ := 0) :=
  let t := unionBits (fun x => 1 <<< x.1) xs ||| skip
  (m &&& t) == m

def finish (k l : ℕ) (F : List Tag) : EndCase → Bool
  | .balanced => k == 3 && (List.finRange 4).all fun i =>
      F.all fun a => (F.filter fun p => p.2 i == a.2 i).length == l+1
  | .done t => refute k l (8-k) F t
  | .more cs => k == 4 && coverBits (poolBits F.length l F 3) cs &&
      cs.all fun (n,t) => refute k l 4 (F ++ [(3,unpack n)]) t

def skipBits (z : ℕ) :=
  (2^z-1) ||| unionBits (fun i => letter i (unpack z i)) [0,1,2,3]

def row (k l : ℕ) (F : List Tag) (z : ℕ) (ws : List (ℕ × EndCase)) :=
  let A := F ++ [(2,unpack z)]
  coverBits (poolBits A.length l A 2) ws (skipBits z) &&
    ws.all fun (w,c) => finish k l (A ++ [(2,unpack w)]) c

def verify (k l : ℕ) (F : List Tag) (data : Data) :=
  coverBits (poolBits F.length l F 2) data &&
    data.all fun (z,ws) => row k l F z ws

end Gap.Four.Fast
