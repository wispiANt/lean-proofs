module

public import Chord.RationalBounds
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Chord.Closing
open RationalBounds

inductive Case
  | one
  | two
  | above
  | below
  | zero
  deriving DecidableEq

def Case.first (case : Case) : Bool :=
  match case with
  | .one | .two => true
  | _ => false

def root (case : Case) : Box :=
  if case.first then ![⟨21/32, 1, true⟩, ⟨0, 11/32, true⟩, ⟨0, 7/64, true⟩]
  else if case = .above then ![⟨0, 1/2, true⟩, ⟨0, 17/32, true⟩, ⟨0, 7/64, true⟩]
  else ![⟨0, 1/2, true⟩, ⟨0, 1/2, true⟩, ⟨0, 3/32, true⟩]

structure Parameters where
  s : Expr
  w : Expr
  k : Expr
  b : Expr
  vh : Expr
  gap : Expr
  r : Expr

def parameters (case : Case) : Parameters :=
  let x := Expr.coord 0
  let y := Expr.coord 1
  let k := Expr.coord 2
  let s := if case.first then y else x
  let w := if case = .one then 1 / (x + 1) else if case = .two then 1 / (x + 2) else y
  let c := if case.first || decide (case = .above) then 1 + k else 1 - k
  let b := c * s * w
  let vh := s + b
  let gap := 1 - s - vh
  ⟨s, w, k, b, vh, gap, c * w * gap / (1 - s)⟩

def outside (case : Case) : Claim :=
  let p := parameters case
  match case with
  | .one => .lt ((Expr.coord 0 + 1) / 7) p.s
  | .two => .le (1 / 3) p.s
  | _ => .either (.lt (1 / 7) (p.s * p.w))
      (.either (.lt (1 / 2) (p.s * (1 + (91 / 100) * p.w))) (.le p.gap 0))

structure Bounds where
  numerator : Expr
  gamma : Expr
  mLower : Expr
  difference : Expr
  eLower : Expr

def bounds (case : Case) : Bounds :=
  let x := Expr.coord 0
  let p := parameters case
  let N := match case with
    | .one => (1 - p.b) / p.gap + (x - p.s) * p.w * (1 + p.k) / (2 * (1 - p.s)) - p.r
    | .two => 1 + 2 * p.s / (1 - 2 * p.s) - p.r
    | .zero => 1 - p.b - p.k / (1 - p.k)
    | _ => 1 - p.b - p.r * p.gap
  let gamma := if case = .zero then N else N / (1 + p.r)
  let δi := if case.first then x else if case = .above then 1 - p.k else 1
  let m1δ := if case.first then x else if case = .above then 1 else 1 + p.k
  let m2δ := if case.first then x else if case = .above then 1 else 1 - p.k
  let mLower := (458 / 1000) - (23 / 100) * m1δ - (8 / 100) * p.vh
  let mUpper := (39 / 100) - (2 / 100) * m2δ + (11 / 100) * p.vh
  let eLower := -(38 / 100) + (472 / 1000) * δi + (155 / 1000) * p.s - (317 / 1000) * p.b
  ⟨N, gamma, mLower, mUpper - mLower, eLower⟩

def conclusion (case : Case) : Claim :=
  let p := parameters case
  let q := bounds case
  let hV := p.vh * (1 - p.vh)
  let eGap := if case.first then p.gap else 1
  let eComparison := Claim.both (.lt 0 q.eLower)
    (.lt 0 (q.gamma * q.eLower * eGap - q.difference * hV))
  let baseGap := if case = .above then p.gap else 1
  let margin := q.gamma * q.mLower - q.difference * baseGap
  let baseComparison := Claim.either (.lt 0 margin) (.lt 0 (margin * p.b + q.gamma * p.k))
  .both (.lt 0 q.numerator)
    (.either (.lt q.difference 0)
      (if case.first || decide (case = .above) then .either eComparison baseComparison
      else eComparison))

def claim (case : Case) : Claim := .either (outside case) (conclusion case)

end Chord.Closing
