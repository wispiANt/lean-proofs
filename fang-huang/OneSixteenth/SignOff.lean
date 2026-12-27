module
public import OneSixteenth.Slice1
public import OneSixteenth.Slice2
public import OneSixteenth.Slice3
public import OneSixteenth.Slice4
public import OneSixteenth.Slice5
public import OneSixteenth.Slice6
public import OneSixteenth.SignData
public import OneSixteenth.Sign

@[expose] public section

set_option Elab.async false


/-! The truncated moment `E (|X| - 3)_+` of a sign form with square sum four, away from four large
coordinates. -/
namespace FangHuang
open Finset Real

def getE (q : ℕ) (u0 u1 : ℕ) (k : ℕ) : ℕ := (bigE q u0 u1 (LN k)).toNat

def segOK (q : ℕ) (mid sg : Bool) (u0 u1 : ℕ) (r : RowD) : Bool :=
  fN (getE q u0 u1 1) fun e1 => fN (getE q u0 u1 2) fun e2 => fN (getE q u0 u1 3) fun e3 =>
  fN (getE q u0 u1 4) fun e4 => fN (getE q u0 u1 5) fun e5 => fN (getE q u0 u1 6) fun e6 =>
  fN ((-251510 - r.1) * 1000000000).toNat fun T =>
    decide (0 ≤ -251510 - r.1) &&
      GRP.all (grpOK mid u0 u1 T (e1, e2, e3, e4, e5, e6) (wgts r (decide (q % 2 = 0)) mid sg))

def segsOK (q : ℕ) (mid sg : Bool) (hi : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | u0, i, [] => match ROWS[i]? with
    | none => false
    | some r => segOK q mid sg u0 hi r
  | u0, i, (u1, j) :: l => (match ROWS[i]? with
    | none => false
    | some r => segOK q mid sg u0 u1 r) && segsOK q mid sg hi u1 j l

/-- First value of the small mass that has to be treated, scale `10^4`. -/
def loF (q : ℕ) (mid : Bool) : ℕ :=
  max (if q = 4 then 1600 else 40000 - 10104*q) (if mid then 1406 else 0)

def caseOK (q : ℕ) (mid sg : Bool) : Bool :=
  decide (40000 - 2500*q < loF q mid) ||
  match DATA.find? (fun d => d.1 == (q, mid, sg)) with
  | none => false
  | some d => decide (d.2.1 ≤ loF q mid) && decide (40000 - 2500*q ≤ d.2.2.2.2) &&
      segsOK q mid sg d.2.2.2.2 d.2.1 d.2.2.1 d.2.2.2.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines1_at0 : Slice.pass 1 Slice.b1_0 ((LN 1).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 1 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines1_at192 : Slice.pass 1 Slice.b1_192 ((LN 1).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 1 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines1_at384 : Slice.pass 1 Slice.b1_384 ((LN 1).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 1 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines1_at576 : Slice.pass 1 Slice.b1_576 ((LN 1).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 1 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines1_at768 : Slice.pass 1 Slice.b1_768 ((LN 1).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 1 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines1_at960 : Slice.pass 1 Slice.b1_960 ((LN 1).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 1 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines1_at1152 : Slice.pass 1 Slice.b1_1152 ((LN 1).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 1 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines1_at1316 : Slice.pass 1 Slice.b1_1316 ((LN 1).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 1 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines1_at1480 : Slice.pass 1 Slice.b1_1480 ((LN 1).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 1 : ℤ))) = true := by decide +kernel

theorem firstLines1 : linesOK 1 ((LN 1).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 1 : ℤ))) = true :=
  Slice.combine1 _ firstLines1_at0 firstLines1_at192 firstLines1_at384 firstLines1_at576 firstLines1_at768 firstLines1_at960 firstLines1_at1152 firstLines1_at1316 firstLines1_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines2_at0 : Slice.pass 2 Slice.b2_0 ((LN 2).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 2 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines2_at192 : Slice.pass 2 Slice.b2_192 ((LN 2).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 2 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines2_at384 : Slice.pass 2 Slice.b2_384 ((LN 2).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 2 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines2_at576 : Slice.pass 2 Slice.b2_576 ((LN 2).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 2 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines2_at768 : Slice.pass 2 Slice.b2_768 ((LN 2).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 2 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines2_at960 : Slice.pass 2 Slice.b2_960 ((LN 2).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 2 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines2_at1152 : Slice.pass 2 Slice.b2_1152 ((LN 2).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 2 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines2_at1316 : Slice.pass 2 Slice.b2_1316 ((LN 2).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 2 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines2_at1480 : Slice.pass 2 Slice.b2_1480 ((LN 2).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 2 : ℤ))) = true := by decide +kernel

theorem firstLines2 : linesOK 2 ((LN 2).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 2 : ℤ))) = true :=
  Slice.combine2 _ firstLines2_at0 firstLines2_at192 firstLines2_at384 firstLines2_at576 firstLines2_at768 firstLines2_at960 firstLines2_at1152 firstLines2_at1316 firstLines2_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines3_at0 : Slice.pass 3 Slice.b3_0 ((LN 3).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 3 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines3_at192 : Slice.pass 3 Slice.b3_192 ((LN 3).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 3 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines3_at384 : Slice.pass 3 Slice.b3_384 ((LN 3).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 3 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines3_at576 : Slice.pass 3 Slice.b3_576 ((LN 3).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 3 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines3_at768 : Slice.pass 3 Slice.b3_768 ((LN 3).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 3 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines3_at960 : Slice.pass 3 Slice.b3_960 ((LN 3).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 3 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines3_at1152 : Slice.pass 3 Slice.b3_1152 ((LN 3).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 3 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines3_at1316 : Slice.pass 3 Slice.b3_1316 ((LN 3).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 3 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines3_at1480 : Slice.pass 3 Slice.b3_1480 ((LN 3).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 3 : ℤ))) = true := by decide +kernel

theorem firstLines3 : linesOK 3 ((LN 3).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 3 : ℤ))) = true :=
  Slice.combine3 _ firstLines3_at0 firstLines3_at192 firstLines3_at384 firstLines3_at576 firstLines3_at768 firstLines3_at960 firstLines3_at1152 firstLines3_at1316 firstLines3_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines4_at0 : Slice.pass 4 Slice.b4_0 ((LN 4).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 4 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines4_at192 : Slice.pass 4 Slice.b4_192 ((LN 4).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 4 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines4_at384 : Slice.pass 4 Slice.b4_384 ((LN 4).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 4 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines4_at576 : Slice.pass 4 Slice.b4_576 ((LN 4).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 4 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines4_at768 : Slice.pass 4 Slice.b4_768 ((LN 4).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 4 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines4_at960 : Slice.pass 4 Slice.b4_960 ((LN 4).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 4 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines4_at1152 : Slice.pass 4 Slice.b4_1152 ((LN 4).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 4 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines4_at1316 : Slice.pass 4 Slice.b4_1316 ((LN 4).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 4 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines4_at1480 : Slice.pass 4 Slice.b4_1480 ((LN 4).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 4 : ℤ))) = true := by decide +kernel

theorem firstLines4 : linesOK 4 ((LN 4).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 4 : ℤ))) = true :=
  Slice.combine4 _ firstLines4_at0 firstLines4_at192 firstLines4_at384 firstLines4_at576 firstLines4_at768 firstLines4_at960 firstLines4_at1152 firstLines4_at1316 firstLines4_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines5_at0 : Slice.pass 5 Slice.b5_0 ((LN 5).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 5 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines5_at192 : Slice.pass 5 Slice.b5_192 ((LN 5).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 5 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines5_at384 : Slice.pass 5 Slice.b5_384 ((LN 5).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 5 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines5_at576 : Slice.pass 5 Slice.b5_576 ((LN 5).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 5 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines5_at768 : Slice.pass 5 Slice.b5_768 ((LN 5).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 5 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines5_at960 : Slice.pass 5 Slice.b5_960 ((LN 5).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 5 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines5_at1152 : Slice.pass 5 Slice.b5_1152 ((LN 5).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 5 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines5_at1316 : Slice.pass 5 Slice.b5_1316 ((LN 5).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 5 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines5_at1480 : Slice.pass 5 Slice.b5_1480 ((LN 5).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 5 : ℤ))) = true := by decide +kernel

theorem firstLines5 : linesOK 5 ((LN 5).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 5 : ℤ))) = true :=
  Slice.combine5 _ firstLines5_at0 firstLines5_at192 firstLines5_at384 firstLines5_at576 firstLines5_at768 firstLines5_at960 firstLines5_at1152 firstLines5_at1316 firstLines5_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines6_at0 : Slice.pass 6 Slice.b6_0 ((LN 6).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 6 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines6_at192 : Slice.pass 6 Slice.b6_192 ((LN 6).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 6 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines6_at384 : Slice.pass 6 Slice.b6_384 ((LN 6).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 6 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines6_at576 : Slice.pass 6 Slice.b6_576 ((LN 6).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 6 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines6_at768 : Slice.pass 6 Slice.b6_768 ((LN 6).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 6 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines6_at960 : Slice.pass 6 Slice.b6_960 ((LN 6).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 6 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines6_at1152 : Slice.pass 6 Slice.b6_1152 ((LN 6).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 6 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines6_at1316 : Slice.pass 6 Slice.b6_1316 ((LN 6).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 6 : ℤ))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstLines6_at1480 : Slice.pass 6 Slice.b6_1480 ((LN 6).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 6 : ℤ))) = true := by decide +kernel

theorem firstLines6 : linesOK 6 ((LN 6).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 6 : ℤ))) = true :=
  Slice.combine6 _ firstLines6_at0 firstLines6_at192 firstLines6_at384 firstLines6_at576 firstLines6_at768 firstLines6_at960 firstLines6_at1152 firstLines6_at1316 firstLines6_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines_ok : (linesOK 1 ((LN 1).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 1 : ℤ)))) = true ∧
    (linesOK 2 ((LN 2).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 2 : ℤ)))) = true ∧
    (linesOK 3 ((LN 3).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 3 : ℤ)))) = true ∧
    (linesOK 4 ((LN 4).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 4 : ℤ)))) = true ∧
    (linesOK 5 ((LN 5).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 5 : ℤ)))) = true ∧
    (linesOK 6 ((LN 6).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 6 : ℤ)))) = true :=
  ⟨firstLines1, firstLines2, firstLines3, firstLines4, firstLines5, firstLines6⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rows_ok : ROWS.all rowOK = true := by decide +kernel

def signsAt (q : ℕ) : Bool :=
  [false, true].all fun mid => [false, true].all fun sg => caseOK q mid sg

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_0 : signsAt 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_1 : signsAt 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_2 : signsAt 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_3 : signsAt 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_4 : signsAt 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_5 : signsAt 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_6 : signsAt 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_7 : signsAt 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_8 : signsAt 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_9 : signsAt 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_10 : signsAt 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_11 : signsAt 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_12 : signsAt 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_13 : signsAt 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_14 : signsAt 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signsAt_15 : signsAt 15 = true := by decide +kernel

theorem cases_ok : ((List.range 16).all fun q => [false, true].all fun mid => [false, true].all fun sg =>
    caseOK q mid sg) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  have h := List.mem_range.mp hq
  change signsAt q = true
  interval_cases q
  exacts [signsAt_0, signsAt_1, signsAt_2, signsAt_3, signsAt_4, signsAt_5, signsAt_6, signsAt_7, signsAt_8, signsAt_9, signsAt_10, signsAt_11, signsAt_12, signsAt_13, signsAt_14, signsAt_15]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem groups_ok : GRP.all (fun g => decide (g.2.1 ≤ 768) && decide (g.1 < g.2.1)) = true := by decide +kernel

theorem line_all (k : ℕ) (h1 : 1 ≤ k) (h6 : k ≤ 6) :
    linesOK k ((LN k).map (fun d => (768, 1548, d.1, d.2)) ++ GRP.map fun g => (g.1, g.2.1, 0, (six g.2.2 k : ℤ))) = true := by
  obtain ⟨a, b, c, d, e, f⟩ := lines_ok
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f

theorem LN_line (k : ℕ) (h1 : 1 ≤ k) (h6 : k ≤ 6) (d : ℤ × ℤ) (hd : d ∈ LN k) : Line k 768 1548 d.1 d.2 :=
  lines_spec k h1 h6 _ (line_all k h1 h6) (768, 1548, d.1, d.2)
    (List.mem_append_left _ (List.mem_map_of_mem hd)) (by norm_num) (by norm_num)

theorem GL_line (k : ℕ) (h1 : 1 ≤ k) (h6 : k ≤ 6) (g : GroupD) (hg : g ∈ GRP) : Line k g.1 g.2.1 0 (six g.2.2 k : ℤ) := by
  have := List.all_eq_true.mp groups_ok g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact lines_spec k h1 h6 _ (line_all k h1 h6) (g.1, g.2.1, 0, (six g.2.2 k : ℤ))
    (List.mem_append_right _ (List.mem_map_of_mem hg)) (by simp only; omega) this.2

/-- A group containing a given small coordinate, below `3/8` when the coordinate is. -/
theorem exists_group (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1/2) :
    ∃ g ∈ GRP, (g.1:ℝ)/1536 ≤ a ∧ a ≤ (g.2.1:ℝ)/1536 ∧ (a ≤ 3/8 → g.2.1 ≤ 576) := by
  have key : ∀ (l : List GroupD) (s : ℕ), l.IsChain (fun g h => g.2.1 = h.1) → (∀ g ∈ l.head?, g.1 = s) →
      (∀ g ∈ l.getLast?, g.2.1 = 768) → l ≠ [] → (s:ℝ)/1536 ≤ a →
      ∃ g ∈ l, (g.1:ℝ)/1536 ≤ a ∧ a ≤ (g.2.1:ℝ)/1536 ∧ ((g.1:ℝ)/1536 < a ∨ g.1 = s) := by
    intro l
    induction l with
    | nil => intro s _ _ _ h; exact absurd rfl h
    | cons g l ih =>
      intro s hc hh hl _ hs
      have hgs : g.1 = s := hh g rfl
      by_cases ha : a ≤ (g.2.1:ℝ)/1536
      · exact ⟨g, List.mem_cons_self, by rw [hgs]; exact hs, ha, Or.inr hgs⟩
      · rw [not_le] at ha
        cases l with
        | nil =>
          have : g.2.1 = 768 := hl g rfl
          rw [this] at ha; norm_num at ha; linarith
        | cons g' l =>
          rw [List.isChain_cons_cons] at hc
          obtain ⟨g'', m, p1, p2, p3⟩ := ih g.2.1 hc.2 (fun x hx => by simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; rw [← hx, hc.1])
            (fun x hx => hl x (by rw [List.getLast?_cons_cons]; exact hx)) (by simp) ha.le
          refine ⟨g'', List.mem_cons_of_mem _ m, p1, p2, Or.inl ?_⟩
          rcases p3 with p | p
          · exact p
          · rw [p]; exact ha
  obtain ⟨g, hg, p1, p2, p3⟩ := key GRP 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simpa using h0)
  refine ⟨g, hg, p1, p2, fun h => ?_⟩
  have fin : ∀ g ∈ GRP, g.2.1 ≤ 576 ∨ 576 ≤ g.1 := by decide +kernel
  rcases fin g hg with h' | h'
  · exact h'
  · exfalso
    have : (576:ℝ) ≤ g.1 := by exact_mod_cast h'
    rcases p3 with p | p
    · rw [div_lt_iff₀ (by norm_num)] at p; linarith
    · omega

theorem segs_find (q : ℕ) (mid sg : Bool) (hi : ℕ) (u : ℝ) (hu : u ≤ (hi:ℝ)/10000) :
    ∀ (l : List (ℕ × ℕ)) (u0 i : ℕ), (u0:ℝ)/10000 ≤ u → segsOK q mid sg hi u0 i l = true →
      ∃ (a b : ℕ) (r : RowD), r ∈ ROWS ∧ (a:ℝ)/10000 ≤ u ∧ u ≤ (b:ℝ)/10000 ∧ segOK q mid sg a b r = true := by
  intro l
  induction l with
  | nil =>
    intro u0 i h0 h
    rw [segsOK] at h
    cases e : ROWS[i]? with
    | none => rw [e] at h; simp at h
    | some r => rw [e] at h; exact ⟨u0, hi, r, List.mem_of_getElem? e, h0, hu, h⟩
  | cons d l ih =>
    intro u0 i h0 h
    obtain ⟨u1, j⟩ := d
    rw [segsOK, Bool.and_eq_true] at h
    rcases le_total u ((u1:ℝ)/10000) with h1 | h1
    · cases e : ROWS[i]? with
      | none => rw [e] at h; simp at h
      | some r => rw [e] at h; exact ⟨u0, u1, r, List.mem_of_getElem? e, h0, h1, h.1⟩
    · exact ih u1 j h1 h.2

variable {n : ℕ}

theorem exc_le_row (r : RowD) (hr : rowOK r = true) (b : Fin n → ℝ) (hb : ∑ i, b i ^ 2 = 4) :
    12 * exc 3 b ≤ 4 + (r.1 + r.2.1 * ∏ i, cos ((1:ℕ) * π * b i / 3) + r.2.2.1 * ∏ i, cos ((2:ℕ) * π * b i / 3)
      + r.2.2.2.1 * ∏ i, cos ((3:ℕ) * π * b i / 3) + r.2.2.2.2.1 * ∏ i, cos ((4:ℕ) * π * b i / 3)
      + r.2.2.2.2.2.1 * ∏ i, cos ((5:ℕ) * π * b i / 3) + r.2.2.2.2.2.2 * ∏ i, cos ((6:ℕ) * π * b i / 3)) / 10^5 := by
  have c (k : ℕ) : ex (fun x => cos (k * π * lin b x / 3)) = ∏ i, cos (k * π * b i / 3) := by
    have h := sum_cos_lin ((k:ℝ) * π / 3) b
    have e1 : (fun x => cos ((k:ℝ) * π * lin b x / 3)) = fun x => cos ((k:ℝ) * π / 3 * lin b x) := by
      funext x; congr 1; ring
    have e2 : ∀ i, cos ((k:ℝ) * π / 3 * b i) = cos ((k:ℝ) * π * b i / 3) := fun i => by congr 1; ring
    rw [e1]; unfold ex; rw [h]; simp only [e2]
    field_simp
  have sq2 : ex (fun x => lin b x ^ 2) = 4 := by
    unfold ex; rw [sum_lin_sq, hb]; field_simp
  have m : 12 * exc 3 b ≤ ex fun x => lin b x ^ 2 + rowTrig r (lin b x) / 10^5 := by
    have := ex_mono (n := n) (φ := fun x => 12 * max (|lin b x| - 3) 0)
      (ψ := fun x => lin b x ^ 2 + rowTrig r (lin b x) / 10^5) (fun x => row_spec r hr (lin b x))
    rw [ex_mul] at this
    exact this
  refine m.trans (le_of_eq ?_)
  have e : (fun x : Vertex n => lin b x ^ 2 + rowTrig r (lin b x) / 10^5) = fun x =>
      lin b x ^ 2 + (((r.1:ℝ)/10^5 + (r.2.1:ℝ)/10^5 * cos ((1:ℕ) * π * lin b x / 3)) + ((r.2.2.1:ℝ)/10^5 * cos ((2:ℕ) * π * lin b x / 3)
      + (r.2.2.2.1:ℝ)/10^5 * cos ((3:ℕ) * π * lin b x / 3)) + ((r.2.2.2.2.1:ℝ)/10^5 * cos ((4:ℕ) * π * lin b x / 3)
      + ((r.2.2.2.2.2.1:ℝ)/10^5 * cos ((5:ℕ) * π * lin b x / 3) + (r.2.2.2.2.2.2:ℝ)/10^5 * cos ((6:ℕ) * π * lin b x / 3)))) := by
    funext x; unfold rowTrig; push_cast; ring
  rw [e]
  simp only [ex_add, ex_mul, ex_const, sq2, c]
  ring


theorem seg_bound (q : ℕ) (mid sg : Bool) (u0 u1 : ℕ) (r : RowD) (hr : r ∈ ROWS) (h : segOK q mid sg u0 u1 r = true)
    (b : Fin n → ℝ) (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1548/1536) (hs : ∑ i, b i ^ 2 = 4)
    (B : Finset (Fin n)) (hB : B = univ.filter fun i => 1/2 < b i) (hq : B.card = q)
    (hu0 : (u0:ℝ)/10000 ≤ ∑ i ∈ univ \ B, b i ^ 2) (hu1 : ∑ i ∈ univ \ B, b i ^ 2 ≤ (u1:ℝ)/10000)
    (hm : mid = false → ∀ i ∈ univ \ B, b i ≤ 3/8)
    (hsg : if sg then 0 ≤ ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3)
      else ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3) ≤ 0) : 12 * exc 3 b ≤ 14849/10000 := by
  classical
  have hrow := exc_le_row r (List.all_eq_true.mp rows_ok r hr) b hs
  have big (i : Fin n) (hi : i ∈ B) : 1/2 < b i := by rw [hB, mem_filter] at hi; exact hi.2
  have small (i : Fin n) (hi : i ∈ univ \ B) : b i ≤ 1/2 := by
    rw [mem_sdiff, hB, mem_filter] at hi
    by_contra hc
    exact hi.2 ⟨mem_univ _, not_le.mp hc⟩
  have hV : ∑ i ∈ B, b i ^ 2 = 4 - ∑ i ∈ univ \ B, b i ^ 2 := by
    rw [← hs, ← sum_sdiff (subset_univ B)]; ring
  have G (i : Fin n) : ∃ g ∈ GRP, i ∈ univ \ B → (g.1:ℝ)/1536 ≤ b i ∧ b i ≤ (g.2.1:ℝ)/1536 ∧ (b i ≤ 3/8 → g.2.1 ≤ 576) := by
    by_cases hi : i ∈ univ \ B
    · obtain ⟨g, hg, h⟩ := exists_group (b i) (h0 i) (small i hi)
      exact ⟨g, hg, fun _ => h⟩
    · obtain ⟨g, hg, -⟩ := exists_group 0 le_rfl (by norm_num)
      exact ⟨g, hg, fun h => absurd h hi⟩
  choose g hgm hg using G
  let P (k : ℕ) : ℝ := ∏ i, cos (k * π * b i / 3)
  let A (k : ℕ) : ℝ := exp (-((getE q u0 u1 k : ℝ)/10^9)) * ∏ i ∈ univ \ B, exp (-((six (g i).2.2 k * b i ^ 2)/10^9))
  have hPA (k : ℕ) (h1' : 1 ≤ k) (h6 : k ≤ 6) : |P k| ≤ A k := by
    simp only [P, A]
    rw [abs_prod, ← prod_sdiff (subset_univ B), mul_comm]
    refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => abs_nonneg _) (exp_pos _).le
    · have := bigE_spec B b k q u0 u1 _ hq hV (by linarith) (by linarith) (fun i hi => ⟨(big i hi).le, h1 i⟩) (LN k)
        (LN_line k h1' h6)
      have e : ((getE q u0 u1 k : ℕ):ℝ) = (bigE q u0 u1 (LN k) : ℝ) := by
        unfold getE; exact_mod_cast Int.toNat_of_nonneg (bigE_nonneg q u0 u1 (LN k))
      rw [e]; exact this
    · refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
      have := GL_line k h1' h6 (g i) (hgm i) (b i) (hg i hi).1 (hg i hi).2.1
      simpa using this
  have s3 : if decide (q % 2 = 0) then 0 ≤ P 3 else P 3 ≤ 0 := by
    have := prod_sign univ B (subset_univ B) (fun i => cos ((3:ℕ) * π * b i / 3)) (fun i hi => ?_) (fun i hi => ?_)
    · rw [hq] at this; simpa [P] using this
    · have p1 := big i hi
      have p2 := h1 i
      have e : ((3:ℕ):ℝ) * π * b i / 3 = π * b i := by push_cast; ring
      rw [e]
      have q1 := mul_pos pi_pos (show 0 < b i - 1/2 by linarith)
      have q2 := mul_pos pi_pos (show 0 < 3/2 - b i by linarith)
      apply cos_nonpos_of_pi_div_two_le_of_le <;> linarith
    · have p1 := small i hi
      have p2 := h0 i
      have e : ((3:ℕ):ℝ) * π * b i / 3 = π * b i := by push_cast; ring
      rw [e]
      have q1 := mul_nonneg pi_pos.le p2
      have q2 := mul_nonneg pi_pos.le (show 0 ≤ 1/2 - b i by linarith)
      apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [pi_pos]
  have s4 : if (if mid then sg else decide (q % 2 = 0)) then 0 ≤ P 4 else P 4 ≤ 0 := by
    cases mid
    · have := prod_sign univ B (subset_univ B) (fun i => cos ((4:ℕ) * π * b i / 3)) (fun i hi => ?_) (fun i hi => ?_)
      · rw [hq] at this; simpa [P] using this
      · have p1 := big i hi
        have p2 := h1 i
        have e : ((4:ℕ):ℝ) * π * b i / 3 = π * (4 * b i / 3) := by push_cast; ring
        rw [e]
        have q1 := mul_pos pi_pos (show 0 < 4 * b i / 3 - 1/2 by linarith)
        have q2 := mul_pos pi_pos (show 0 < 3/2 - 4 * b i / 3 by linarith)
        apply cos_nonpos_of_pi_div_two_le_of_le <;> linarith
      · have p1 := hm rfl i hi
        have p2 := h0 i
        have e : ((4:ℕ):ℝ) * π * b i / 3 = π * (4 * b i / 3) := by push_cast; ring
        rw [e]
        have q1 := mul_nonneg pi_pos.le (show 0 ≤ 4 * b i / 3 by linarith)
        have q2 := mul_nonneg pi_pos.le (show 0 ≤ 1/2 - 4 * b i / 3 by linarith)
        apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [pi_pos]
    · simpa [P] using hsg
  have s2 : (!mid) = true → if sg then 0 ≤ P 2 else P 2 ≤ 0 := by
    intro h
    cases mid
    · simpa [P] using hsg
    · simp at h
  rw [segOK] at h
  simp only [fN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hT, hall⟩ := h
  have J := jensen_groups (univ \ B) b _ _ (fun k => six (getE q u0 u1 1, getE q u0 u1 2, getE q u0 u1 3, getE q u0 u1 4, getE q u0 u1 5, getE q u0 u1 6) k)
    (fun k => six (wgts r (decide (q % 2 = 0)) mid sg) k) (fun k => Nat.cast_nonneg _) mid GRP rfl
    (fun g hg => grpOK_spec mid u0 u1 _ _ _ g (List.all_eq_true.mp hall g hg) _ hu0 hu1) g (fun i _ => hgm i)
    (fun i hi => (hg i hi).1) (fun h i hi => (hg i hi).2.2 (hm h i hi)) (GRP.head (by decide))
    (List.head_mem _) (by decide) (by decide)
  rw [sum_six] at J
  have T : (((-251510 - r.1) * 1000000000).toNat : ℝ)/10^9 = -251510 - r.1 := by
    have : ((((-251510 - r.1) * 1000000000).toNat : ℤ):ℝ) = (((-251510 - r.1) * 1000000000 : ℤ):ℝ) := by
      rw [Int.toNat_of_nonneg (by positivity)]
    rw [Int.cast_natCast] at this
    rw [this]; push_cast; ring
  rw [T] at J
  have w1 := wgt_spec r.2.1 false true (P 1) (A 1) (hPA 1 (by norm_num) (by norm_num)) (by simp)
  have w2 := wgt_spec r.2.2.1 (!mid) sg (P 2) (A 2) (hPA 2 (by norm_num) (by norm_num)) s2
  have w3 := wgt_spec r.2.2.2.1 true (decide (q % 2 = 0)) (P 3) (A 3) (hPA 3 (by norm_num) (by norm_num)) (fun _ => s3)
  have w4 := wgt_spec r.2.2.2.2.1 true (if mid then sg else decide (q % 2 = 0)) (P 4) (A 4) (hPA 4 (by norm_num) (by norm_num)) (fun _ => s4)
  have w5 := wgt_spec r.2.2.2.2.2.1 false true (P 5) (A 5) (hPA 5 (by norm_num) (by norm_num)) (by simp)
  have w6 := wgt_spec r.2.2.2.2.2.2 false true (P 6) (A 6) (hPA 6 (by norm_num) (by norm_num)) (by simp)
  simp only [A, P, wgts, six] at J w1 w2 w3 w4 w5 w6
  refine hrow.trans ?_
  have : (r.1 + r.2.1 * ∏ i, cos ((1:ℕ) * π * b i / 3) + r.2.2.1 * ∏ i, cos ((2:ℕ) * π * b i / 3)
      + r.2.2.2.1 * ∏ i, cos ((3:ℕ) * π * b i / 3) + r.2.2.2.2.1 * ∏ i, cos ((4:ℕ) * π * b i / 3)
      + r.2.2.2.2.2.1 * ∏ i, cos ((5:ℕ) * π * b i / 3) + r.2.2.2.2.2.2 * ∏ i, cos ((6:ℕ) * π * b i / 3)) ≤ (-251510:ℝ) := by
    linarith
  have := div_le_div_of_nonneg_right this (show (0:ℝ) ≤ 10^5 by norm_num)
  refine (add_le_add_right this 4).trans (by norm_num)

/-- The sign bound with room, away from four large coordinates. -/
theorem sign_off (b : Fin n → ℝ) (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ^ 2 ≤ 10104/10000) (hs : ∑ i, b i ^ 2 = 4)
    (off : ∀ B : Finset (Fin n), B.card = 4 → 16/100 ≤ ∑ i ∈ univ \ B, b i ^ 2) : 12 * exc 3 b ≤ 14849/10000 := by
  classical
  set B : Finset (Fin n) := univ.filter fun i => 1/2 < b i with hB
  set u := ∑ i ∈ univ \ B, b i ^ 2 with hu
  have hbl (i : Fin n) : b i ≤ 1548/1536 := by
    by_contra hc
    have := h1 i
    have := not_le.mp hc
    nlinarith
  have big (i : Fin n) (hi : i ∈ B) : 1/2 < b i := by rw [hB, mem_filter] at hi; exact hi.2
  have hV : ∑ i ∈ B, b i ^ 2 = 4 - u := by
    rw [← hs, ← sum_sdiff (subset_univ B)]; ring
  have up : (B.card:ℝ) * (1/4) ≤ 4 - u := by
    rw [← hV, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    have := big i hi; nlinarith
  have lo : 4 - u ≤ (B.card:ℝ) * (10104/10000) := by
    rw [← hV, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => h1 i
  have u0 : 0 ≤ u := by positivity
  have hq16 : B.card < 16 ∨ B.card = 16 := by
    have : (B.card:ℝ) ≤ 16 := by linarith
    have : B.card ≤ 16 := by exact_mod_cast this
    omega
  have hq : B.card < 16 := by
    refine hq16.resolve_right fun h => ?_
    have ne : B.Nonempty := card_pos.mp (by omega)
    have : ∑ i ∈ B, (1/4:ℝ) < ∑ i ∈ B, b i ^ 2 := sum_lt_sum_of_nonempty ne fun i hi => by have := big i hi; nlinarith
    rw [sum_const, h, hV] at this; norm_num at this; linarith
  let mid : Bool := decide (∃ i ∈ univ \ B, 3/8 < b i)
  let sg : Bool := decide (0 ≤ ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3))
  have hsg : if sg then 0 ≤ ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3)
      else ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3) ≤ 0 := by
    by_cases h : 0 ≤ ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3)
    · have : sg = true := decide_eq_true h
      rw [this]; exact h
    · have : sg = false := decide_eq_false h
      rw [this]; exact (not_le.mp h).le
  have hm : mid = false → ∀ i ∈ univ \ B, b i ≤ 3/8 := by
    intro h i hi
    by_contra hc
    exact of_decide_eq_false h ⟨i, hi, not_le.mp hc⟩
  have hmid : mid = true → 1406/10000 ≤ u := by
    intro h
    obtain ⟨i, hi, hc⟩ := of_decide_eq_true h
    have := single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) hi
    nlinarith
  have hlo : (loF B.card mid : ℝ)/10000 ≤ u := by
    rw [div_le_iff₀ (by norm_num)]
    unfold loF
    push_cast
    apply max_le
    · split_ifs with h4
      · have := off B h4; push_cast; linarith
      · rcases le_total (10104 * B.card) 40000 with h | h
        · rw [Nat.cast_sub h]; push_cast; linarith
        · rw [Nat.sub_eq_zero_of_le h]; push_cast; positivity
    · split_ifs with h
      · have := hmid h; push_cast; linarith
      · push_cast; positivity
  have hhi : u ≤ ((40000 - 2500*B.card : ℕ):ℝ)/10000 := by
    rw [le_div_iff₀ (by norm_num), Nat.cast_sub (by omega)]; push_cast; linarith
  have hc := List.all_eq_true.mp cases_ok B.card (List.mem_range.mpr hq)
  have hc := List.all_eq_true.mp hc mid (by cases mid <;> simp)
  have hc := List.all_eq_true.mp hc sg (by cases sg <;> simp)
  rw [caseOK, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hc | hc
  · exfalso
    have : ((40000 - 2500*B.card : ℕ):ℝ) < (loF B.card mid : ℝ) := by exact_mod_cast hc
    have := hlo.trans hhi
    rw [div_le_div_iff_of_pos_right (by norm_num)] at this
    linarith
  · cases e : DATA.find? (fun d => d.1 == (B.card, mid, sg)) with
    | none => rw [e] at hc; simp at hc
    | some d =>
      rw [e] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      have c1' : (d.2.1:ℝ)/10000 ≤ u := by
        refine le_trans ?_ hlo; gcongr
      have c2' : u ≤ (d.2.2.2.2:ℝ)/10000 := by
        refine hhi.trans ?_; gcongr
      obtain ⟨a, b', r, hr, ha, hb, hseg⟩ := segs_find B.card mid sg d.2.2.2.2 u c2' _ _ _ c1' c3
      exact seg_bound B.card mid sg a b' r hr hseg b h0 hbl hs B hB rfl ha hb hm hsg

end FangHuang
