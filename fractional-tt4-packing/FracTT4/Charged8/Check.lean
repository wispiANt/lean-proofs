module

public import FracTT4.Local8.Check

@[expose] public section

/-!
# The charged eight-vertex lemma `9 * link + inside ≥ 9`: computable checkers

Only `pairOK` and the value test in `check` differ from `FracTT4.Local8.Check`; every other
checker (folds, arc oracles, certificate and extension formats) is the Local8 one.
-/

set_option maxRecDepth 100000

namespace FracTT4.C8

open FracTT4.L8

/-- Scaled dual row for the pair `{i, j}`: a marked link (`j = 7`, cost `9`) has capacity `9 * den`
against `load + ∑_{u ≠ i} s_u`; an inside pair (cost `1`) has `load ≤ den + s_i + s_j`. -/
noncomputable def pairOK (c : Cert) (i j : Nat) : Bool :=
  bif j == 7 then Nat.ble (load c.cv i j + stot c.s) (9 * c.den + lget c.s i)
  else Nat.ble (load c.cv i j) (c.den + lget c.s i + lget c.s j)

/-- Scaled dual feasibility for the marked tournament `G` (mark `7`), value `≥ 9`. -/
noncomputable def check (G : Nat → Nat → Bool) (c : Cert) : Bool :=
  Nat.blt 0 c.den && Nat.ble (9 * c.den) (lsum Cov.w c.cv) && lall (quadOK G) c.cv &&
  lall (fun p => pairOK c p.1 p.2) pairs

/-- 128 certificates for the marked tournaments `R + 7`, out-neighbourhood `m = 0, 1, …`. -/
noncomputable def rowOK (R : Nat) (cs : List Cert) : Bool :=
  allIdx (fun m c => check (extArc 7 R m) c) cs 0 && Nat.beq (lsum (fun _ => 1) cs) 128

noncomputable def groupsOK (gs : List (Nat × List Cert)) : Bool := lall (fun g => rowOK g.1 g.2) gs

end FracTT4.C8
