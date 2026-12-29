module

public import GeneralPosition.Interval
public import Lean.Elab.Term
public meta import GeneralPosition.Scalar
meta import GeneralPosition.Interval
meta import Lean.Elab.Term

@[expose] public section

/-! Untrusted witness decompression. The kernel checks the expanded
application of certify, including the reflexivity proof of interval. -/
namespace Cascade.Scalar
open Lean

private meta def expandMoves (b c : Nat) (costs : List (Nat × Nat)) (t M X : Nat) : Moves :=
  match costs with
  | [] => []
  | (w,k)::rest =>
    let L := up X (k*(k-1))
    let us := (List.range (k-2)).map fun j =>
      let i := j+2
      min (b-c) (max c ((Nat.sqrt (4*i*(i-1)*L-1)+1)/2))
    let g := up (L-(M-w)) (t-1)
    (w,us)::expandMoves b c rest (t-1) (M-w) (1+(g-1)*(g-2))

private meta def expand (args : Array Nat) : Expr := Id.run do
  let a := args[0]!
  let b := args[1]!
  let q := args[2]!
  let H := args[5]!
  let B := args[6]!
  let Z := args[7]!
  let mut n := max (a+up (707*a) 1000+1) (2*a+1-tri H)
  let mut e := H
  let mut T := 0
  let mut P := 0
  let mut ss : Stages := []
  let mut idx := 9
  for _ in [:args[8]!] do
    let c := args[idx]!
    let t := args[idx+1]!
    let band := args[idx+2]! == 1
    let count := args[idx+3]!
    idx := idx+4
    let mut costs := []
    for _ in [:count] do
      costs := (args[idx]!,args[idx+1]!)::costs
      idx := idx+2
    let u := if band then t-T+1 else t+1
    let M := n-(if band then 0 else P)-(e+1)*u
    let ps := expandMoves b c costs.reverse u M (cap b c+1)
    ss := (c,t,band,ps)::ss
    n := max n (2*a+1-c*(c-1)/2)
    P := P+(e-c+1)*t
    T := t
    e := c-1
  let ranks := (List.range q).map (q-·)
  let mut ls : Layers := []
  for j in [:10] do
    let h := 10-j
    let F := args[idx+h-1]!
    let vs := ranks.map fun i =>
      let y := max (i+1) (n-h*(i+1))
      (Nat.sqrt (i*(i+1)*(y-i)*scale^4) / max 1 F,1+Nat.sqrt (q*scale*scale/i))
    ls := (F,vs)::ls
  let es := ranks.map fun i => Nat.sqrt ((q+1)*(q+2)*(n-i-1-B))
  let hf := #[``factor1,``factor2,``factor3,``factor4,``factor5,``factor6][q-1]!
  return mkAppN (mkConst ``certify) #[
    toExpr a,toExpr b,toExpr q,toExpr args[3]!,toExpr args[4]!,toExpr H,
    toExpr ss.reverse,toExpr B,toExpr Z,toExpr ls,toExpr es,mkConst hf,
    mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``true)]

elab "certificate " s:str : term => do
  let some xs := (s.getString.splitOn " ").mapM String.toNat? | throwError "invalid certificate"
  return expand xs.toArray

end Cascade.Scalar
