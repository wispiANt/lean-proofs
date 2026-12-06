module

public import Tuza32.C4Sum
public import Tuza32.C4CertDefs

@[expose] public section

/-!
# Tuza 32, `n ≡ 4 (mod 12)`: the special states and the weights (generated)

`cA0 … cA3` are the minimum-cost star/tripole states for `κ ≥ 5` (residue 4: star `0111` with
tripole `011`, `101`, `110` (5 pairs on `O`) and `111` (6 pairs)); `cB0 … cB14` those for `κ = 4`
(4 pairs on `O`). A state is the set of special pair indices sent to `O`.

`W_<c>_<uO> T dQ k i`: the table-4 average weight of `i` labels on `O` for special state `c`, `u` on `O`
iff `uO`, `k` dipoles wholly on `O`; `E_<c>_<uO>` proves it from the type table.
`mix*`: the mixtures of the states (state-averaged weights) equal the closed forms `WWs`, `WW4`.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin.C4

open Tuza32 Tuza32.Margin Tuza32.Margin.R4 Tuza32.Cert

/-- Evaluate `HK` on a key written with lists. -/
lemma HK_K (dQ : ℚ) (c : ℕ → Bool) (uO : Bool) (κ : ℚ) (φ : ℕ → ℚ) (sv : List ℕ) (hu : Bool)
    (dd : List ℕ) :
    HK dQ c uO κ φ (Spec.K sv hu dd) = ∑ h ∈ range 4, Psel dd.length dd.sum dQ κ h *
      φ ((sv.map fun i => (c i).toNat).sum + (if hu then uO.toNat else 0) + h) := by
  simp only [HK, baseK, Spec.K, Multiset.coe_card, Multiset.sum_coe, Multiset.map_coe]
  try rfl

lemma P1_two (d κ : ℚ) : P1 d κ 2 = 0 := rfl
lemma P1_three (d κ : ℚ) : P1 d κ 3 = 0 := rfl
lemma P2_zero (d κ : ℚ) : P2 d κ 0 = 0 := rfl
lemma P2_three (d κ : ℚ) : P2 d κ 3 = 0 := rfl
lemma wU_three (d κ : ℚ) : wU d κ false 3 = 0 := rfl
lemma wD_zero (d κ : ℚ) : wD d κ 0 = 0 := rfl

def cA0 (i : ℕ) : Bool := decide (i ∈ ({1, 2, 3, 5, 6} : Finset ℕ))
def cA1 (i : ℕ) : Bool := decide (i ∈ ({1, 2, 3, 4, 6} : Finset ℕ))
def cA2 (i : ℕ) : Bool := decide (i ∈ ({1, 2, 3, 4, 5} : Finset ℕ))
def cA3 (i : ℕ) : Bool := decide (i ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ))
def cB0 (i : ℕ) : Bool := decide (i ∈ ({2, 3, 5, 6} : Finset ℕ))
def cB1 (i : ℕ) : Bool := decide (i ∈ ({2, 3, 4, 6} : Finset ℕ))
def cB2 (i : ℕ) : Bool := decide (i ∈ ({2, 3, 4, 5} : Finset ℕ))
def cB3 (i : ℕ) : Bool := decide (i ∈ ({1, 3, 5, 6} : Finset ℕ))
def cB4 (i : ℕ) : Bool := decide (i ∈ ({1, 3, 4, 6} : Finset ℕ))
def cB5 (i : ℕ) : Bool := decide (i ∈ ({1, 3, 4, 5} : Finset ℕ))
def cB6 (i : ℕ) : Bool := decide (i ∈ ({1, 2, 3, 6} : Finset ℕ))
def cB7 (i : ℕ) : Bool := decide (i ∈ ({1, 2, 3, 5} : Finset ℕ))
def cB8 (i : ℕ) : Bool := decide (i ∈ ({1, 2, 3, 4} : Finset ℕ))
def cB9 (i : ℕ) : Bool := decide (i ∈ ({0, 2, 5, 6} : Finset ℕ))
def cB10 (i : ℕ) : Bool := decide (i ∈ ({0, 2, 4, 6} : Finset ℕ))
def cB11 (i : ℕ) : Bool := decide (i ∈ ({0, 2, 4, 5} : Finset ℕ))
def cB12 (i : ℕ) : Bool := decide (i ∈ ({0, 1, 5, 6} : Finset ℕ))
def cB13 (i : ℕ) : Bool := decide (i ∈ ({0, 1, 4, 6} : Finset ℕ))
def cB14 (i : ℕ) : Bool := decide (i ∈ ({0, 1, 4, 5} : Finset ℕ))

def W_A0_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((6)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((12) + (30) * T) * wU dQ k false 0
  | 1 => ((22)) * P1 dQ k 0 +
      ((6)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((24) + (60) * T) * wU dQ k false 0 +
      ((12) + (30) * T) * wU dQ k false 1
  | 2 => ((23)) * P1 dQ k 0 +
      ((22)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((9)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((24) + (60) * T) * wU dQ k false 1 +
      ((12) + (30) * T) * wU dQ k false 2
  | 3 => ((23)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((24) + (60) * T) * wU dQ k false 2
  | _ => 0

def W_A1_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((5)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((13) + (30) * T) * wU dQ k false 0
  | 1 => ((22)) * P1 dQ k 0 +
      ((5)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((23) + (60) * T) * wU dQ k false 0 +
      ((13) + (30) * T) * wU dQ k false 1
  | 2 => ((24)) * P1 dQ k 0 +
      ((22)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((8)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((23) + (60) * T) * wU dQ k false 1 +
      ((13) + (30) * T) * wU dQ k false 2
  | 3 => ((24)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((23) + (60) * T) * wU dQ k false 2
  | _ => 0

def W_A2_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((4)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((13) + (30) * T) * wU dQ k false 0
  | 1 => ((24)) * P1 dQ k 0 +
      ((4)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((23) + (60) * T) * wU dQ k false 0 +
      ((13) + (30) * T) * wU dQ k false 1
  | 2 => ((23)) * P1 dQ k 0 +
      ((24)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((23) + (60) * T) * wU dQ k false 1 +
      ((13) + (30) * T) * wU dQ k false 2
  | 3 => ((23)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((23) + (60) * T) * wU dQ k false 2
  | _ => 0

def W_A3_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((2)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((8) + (18) * T) * wU dQ k false 0
  | 1 => ((14)) * P1 dQ k 0 +
      ((2)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((28) + (72) * T) * wU dQ k false 0 +
      ((8) + (18) * T) * wU dQ k false 1
  | 2 => ((35)) * P1 dQ k 0 +
      ((14)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((9)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((28) + (72) * T) * wU dQ k false 1 +
      ((8) + (18) * T) * wU dQ k false 2
  | 3 => ((35)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((28) + (72) * T) * wU dQ k false 2
  | _ => 0

def W_B0_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((8)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((19) + (42) * T) * wU dQ k false 0
  | 1 => ((26)) * P1 dQ k 0 +
      ((8)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((17) + (48) * T) * wU dQ k false 0 +
      ((19) + (42) * T) * wU dQ k false 1
  | 2 => ((17)) * P1 dQ k 0 +
      ((26)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((17) + (48) * T) * wU dQ k false 1 +
      ((19) + (42) * T) * wU dQ k false 2
  | 3 => ((17)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((17) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B1_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((7)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((20) + (42) * T) * wU dQ k false 0
  | 1 => ((26)) * P1 dQ k 0 +
      ((7)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((16) + (48) * T) * wU dQ k false 0 +
      ((20) + (42) * T) * wU dQ k false 1
  | 2 => ((18)) * P1 dQ k 0 +
      ((26)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((16) + (48) * T) * wU dQ k false 1 +
      ((20) + (42) * T) * wU dQ k false 2
  | 3 => ((18)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((16) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B2_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((7)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((20) + (42) * T) * wU dQ k false 0
  | 1 => ((26)) * P1 dQ k 0 +
      ((7)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((16) + (48) * T) * wU dQ k false 0 +
      ((20) + (42) * T) * wU dQ k false 1
  | 2 => ((18)) * P1 dQ k 0 +
      ((26)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((16) + (48) * T) * wU dQ k false 1 +
      ((20) + (42) * T) * wU dQ k false 2
  | 3 => ((18)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((16) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B3_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((13)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((15) + (42) * T) * wU dQ k false 0
  | 1 => ((26)) * P1 dQ k 0 +
      ((13)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((21) + (48) * T) * wU dQ k false 0 +
      ((15) + (42) * T) * wU dQ k false 1
  | 2 => ((12)) * P1 dQ k 0 +
      ((26)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((8)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((21) + (48) * T) * wU dQ k false 1 +
      ((15) + (42) * T) * wU dQ k false 2
  | 3 => ((12)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((1)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((21) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B4_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((11)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((16) + (42) * T) * wU dQ k false 0
  | 1 => ((28)) * P1 dQ k 0 +
      ((11)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((20) + (48) * T) * wU dQ k false 0 +
      ((16) + (42) * T) * wU dQ k false 1
  | 2 => ((12)) * P1 dQ k 0 +
      ((28)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((8)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((20) + (48) * T) * wU dQ k false 1 +
      ((16) + (42) * T) * wU dQ k false 2
  | 3 => ((12)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((1)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((20) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B5_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((10)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((16) + (42) * T) * wU dQ k false 0
  | 1 => ((30)) * P1 dQ k 0 +
      ((10)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((20) + (48) * T) * wU dQ k false 0 +
      ((16) + (42) * T) * wU dQ k false 1
  | 2 => ((11)) * P1 dQ k 0 +
      ((30)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((20) + (48) * T) * wU dQ k false 1 +
      ((16) + (42) * T) * wU dQ k false 2
  | 3 => ((11)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((20) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B6_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((11)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((17) + (42) * T) * wU dQ k false 0
  | 1 => ((26)) * P1 dQ k 0 +
      ((11)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((19) + (48) * T) * wU dQ k false 0 +
      ((17) + (42) * T) * wU dQ k false 1
  | 2 => ((14)) * P1 dQ k 0 +
      ((26)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((19) + (48) * T) * wU dQ k false 1 +
      ((17) + (42) * T) * wU dQ k false 2
  | 3 => ((14)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((1)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((19) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B7_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((10)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((17) + (42) * T) * wU dQ k false 0
  | 1 => ((28)) * P1 dQ k 0 +
      ((10)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((19) + (48) * T) * wU dQ k false 0 +
      ((17) + (42) * T) * wU dQ k false 1
  | 2 => ((13)) * P1 dQ k 0 +
      ((28)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((19) + (48) * T) * wU dQ k false 1 +
      ((17) + (42) * T) * wU dQ k false 2
  | 3 => ((13)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((19) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B8_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((9)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((18) + (42) * T) * wU dQ k false 0
  | 1 => ((28)) * P1 dQ k 0 +
      ((9)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((18) + (48) * T) * wU dQ k false 0 +
      ((18) + (42) * T) * wU dQ k false 1
  | 2 => ((14)) * P1 dQ k 0 +
      ((28)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((18) + (48) * T) * wU dQ k false 1 +
      ((18) + (42) * T) * wU dQ k false 2
  | 3 => ((14)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((1)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((18) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B9_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((5)) * P1 dQ k 0 +
      ((2)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((19) + (42) * T) * wU dQ k false 0
  | 1 => ((32)) * P1 dQ k 0 +
      ((5)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((17) + (48) * T) * wU dQ k false 0 +
      ((19) + (42) * T) * wU dQ k false 1
  | 2 => ((14)) * P1 dQ k 0 +
      ((32)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((17) + (48) * T) * wU dQ k false 1 +
      ((19) + (42) * T) * wU dQ k false 2
  | 3 => ((14)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((17) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B10_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((5)) * P1 dQ k 0 +
      ((2)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((20) + (42) * T) * wU dQ k false 0
  | 1 => ((30)) * P1 dQ k 0 +
      ((5)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((16) + (48) * T) * wU dQ k false 0 +
      ((20) + (42) * T) * wU dQ k false 1
  | 2 => ((16)) * P1 dQ k 0 +
      ((30)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((16) + (48) * T) * wU dQ k false 1 +
      ((20) + (42) * T) * wU dQ k false 2
  | 3 => ((16)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((1)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((16) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B11_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((7)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((20) + (42) * T) * wU dQ k false 0
  | 1 => ((26)) * P1 dQ k 0 +
      ((7)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((8)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((16) + (48) * T) * wU dQ k false 0 +
      ((20) + (42) * T) * wU dQ k false 1
  | 2 => ((18)) * P1 dQ k 0 +
      ((26)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((16) + (48) * T) * wU dQ k false 1 +
      ((20) + (42) * T) * wU dQ k false 2
  | 3 => ((18)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((16) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B12_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((11)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((15) + (42) * T) * wU dQ k false 0
  | 1 => ((30)) * P1 dQ k 0 +
      ((11)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((21) + (48) * T) * wU dQ k false 0 +
      ((15) + (42) * T) * wU dQ k false 1
  | 2 => ((10)) * P1 dQ k 0 +
      ((30)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((21) + (48) * T) * wU dQ k false 1 +
      ((15) + (42) * T) * wU dQ k false 2
  | 3 => ((10)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((21) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B13_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((10)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((16) + (42) * T) * wU dQ k false 0
  | 1 => ((30)) * P1 dQ k 0 +
      ((10)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((20) + (48) * T) * wU dQ k false 0 +
      ((16) + (42) * T) * wU dQ k false 1
  | 2 => ((11)) * P1 dQ k 0 +
      ((30)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((20) + (48) * T) * wU dQ k false 1 +
      ((16) + (42) * T) * wU dQ k false 2
  | 3 => ((11)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((20) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_B14_0 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((11)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((16) + (42) * T) * wU dQ k false 0
  | 1 => ((28)) * P1 dQ k 0 +
      ((11)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((20) + (48) * T) * wU dQ k false 0 +
      ((16) + (42) * T) * wU dQ k false 1
  | 2 => ((12)) * P1 dQ k 0 +
      ((28)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((20) + (48) * T) * wU dQ k false 1 +
      ((16) + (42) * T) * wU dQ k false 2
  | 3 => ((12)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((1)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((20) + (48) * T) * wU dQ k false 2
  | _ => 0

def W_A0_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((4)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((8) + (24) * T) * wU dQ k false 0
  | 1 => ((22)) * P1 dQ k 0 +
      ((4)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((28) + (66) * T) * wU dQ k false 0 +
      ((8) + (24) * T) * wU dQ k false 1
  | 2 => ((25)) * P1 dQ k 0 +
      ((22)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((8)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((28) + (66) * T) * wU dQ k false 1 +
      ((8) + (24) * T) * wU dQ k false 2
  | 3 => ((25)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((28) + (66) * T) * wU dQ k false 2
  | _ => 0

def W_A1_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((3)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((9) + (24) * T) * wU dQ k false 0
  | 1 => ((22)) * P1 dQ k 0 +
      ((3)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((1)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((27) + (66) * T) * wU dQ k false 0 +
      ((9) + (24) * T) * wU dQ k false 1
  | 2 => ((26)) * P1 dQ k 0 +
      ((22)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((27) + (66) * T) * wU dQ k false 1 +
      ((9) + (24) * T) * wU dQ k false 2
  | 3 => ((26)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((27) + (66) * T) * wU dQ k false 2
  | _ => 0

def W_A2_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((1)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((9) + (24) * T) * wU dQ k false 0
  | 1 => ((26)) * P1 dQ k 0 +
      ((1)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((27) + (66) * T) * wU dQ k false 0 +
      ((9) + (24) * T) * wU dQ k false 1
  | 2 => ((24)) * P1 dQ k 0 +
      ((26)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((27) + (66) * T) * wU dQ k false 1 +
      ((9) + (24) * T) * wU dQ k false 2
  | 3 => ((24)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((27) + (66) * T) * wU dQ k false 2
  | _ => 0

def W_A3_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((4) + (12) * T) * wU dQ k false 0
  | 1 => ((14)) * P1 dQ k 0 +
      ((1)) * P2 dQ k 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((32) + (78) * T) * wU dQ k false 0 +
      ((4) + (12) * T) * wU dQ k false 1
  | 2 => ((37)) * P1 dQ k 0 +
      ((14)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((32) + (78) * T) * wU dQ k false 1 +
      ((4) + (12) * T) * wU dQ k false 2
  | 3 => ((37)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((9)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((32) + (78) * T) * wU dQ k false 2
  | _ => 0

def W_B0_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((6)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((15) + (36) * T) * wU dQ k false 0
  | 1 => ((26)) * P1 dQ k 0 +
      ((6)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((21) + (54) * T) * wU dQ k false 0 +
      ((15) + (36) * T) * wU dQ k false 1
  | 2 => ((19)) * P1 dQ k 0 +
      ((26)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((21) + (54) * T) * wU dQ k false 1 +
      ((15) + (36) * T) * wU dQ k false 2
  | 3 => ((19)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((21) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B1_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((5)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((16) + (36) * T) * wU dQ k false 0
  | 1 => ((26)) * P1 dQ k 0 +
      ((5)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((20) + (54) * T) * wU dQ k false 0 +
      ((16) + (36) * T) * wU dQ k false 1
  | 2 => ((20)) * P1 dQ k 0 +
      ((26)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((20) + (54) * T) * wU dQ k false 1 +
      ((16) + (36) * T) * wU dQ k false 2
  | 3 => ((20)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((20) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B2_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((4)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((16) + (36) * T) * wU dQ k false 0
  | 1 => ((28)) * P1 dQ k 0 +
      ((4)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((20) + (54) * T) * wU dQ k false 0 +
      ((16) + (36) * T) * wU dQ k false 1
  | 2 => ((19)) * P1 dQ k 0 +
      ((28)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((20) + (54) * T) * wU dQ k false 1 +
      ((16) + (36) * T) * wU dQ k false 2
  | 3 => ((19)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((20) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B3_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((10)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((11) + (36) * T) * wU dQ k false 0
  | 1 => ((28)) * P1 dQ k 0 +
      ((10)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((1)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((25) + (54) * T) * wU dQ k false 0 +
      ((11) + (36) * T) * wU dQ k false 1
  | 2 => ((13)) * P1 dQ k 0 +
      ((28)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((9)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((25) + (54) * T) * wU dQ k false 1 +
      ((11) + (36) * T) * wU dQ k false 2
  | 3 => ((13)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((25) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B4_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((8)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((12) + (36) * T) * wU dQ k false 0
  | 1 => ((30)) * P1 dQ k 0 +
      ((8)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((24) + (54) * T) * wU dQ k false 0 +
      ((12) + (36) * T) * wU dQ k false 1
  | 2 => ((13)) * P1 dQ k 0 +
      ((30)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((24) + (54) * T) * wU dQ k false 1 +
      ((12) + (36) * T) * wU dQ k false 2
  | 3 => ((13)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((24) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B5_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((6)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((12) + (36) * T) * wU dQ k false 0
  | 1 => ((34)) * P1 dQ k 0 +
      ((6)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((24) + (54) * T) * wU dQ k false 0 +
      ((12) + (36) * T) * wU dQ k false 1
  | 2 => ((11)) * P1 dQ k 0 +
      ((34)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((24) + (54) * T) * wU dQ k false 1 +
      ((12) + (36) * T) * wU dQ k false 2
  | 3 => ((11)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((24) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B6_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((9)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((13) + (36) * T) * wU dQ k false 0
  | 1 => ((26)) * P1 dQ k 0 +
      ((9)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((23) + (54) * T) * wU dQ k false 0 +
      ((13) + (36) * T) * wU dQ k false 1
  | 2 => ((16)) * P1 dQ k 0 +
      ((26)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((9)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((23) + (54) * T) * wU dQ k false 1 +
      ((13) + (36) * T) * wU dQ k false 2
  | 3 => ((16)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((23) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B7_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((7)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((13) + (36) * T) * wU dQ k false 0
  | 1 => ((30)) * P1 dQ k 0 +
      ((7)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((23) + (54) * T) * wU dQ k false 0 +
      ((13) + (36) * T) * wU dQ k false 1
  | 2 => ((14)) * P1 dQ k 0 +
      ((30)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((5)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((23) + (54) * T) * wU dQ k false 1 +
      ((13) + (36) * T) * wU dQ k false 2
  | 3 => ((14)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((23) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B8_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((6)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((14) + (36) * T) * wU dQ k false 0
  | 1 => ((30)) * P1 dQ k 0 +
      ((6)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((22) + (54) * T) * wU dQ k false 0 +
      ((14) + (36) * T) * wU dQ k false 1
  | 2 => ((15)) * P1 dQ k 0 +
      ((30)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((22) + (54) * T) * wU dQ k false 1 +
      ((14) + (36) * T) * wU dQ k false 2
  | 3 => ((15)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((22) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B9_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((5)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((15) + (36) * T) * wU dQ k false 0
  | 1 => ((28)) * P1 dQ k 0 +
      ((5)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((21) + (54) * T) * wU dQ k false 0 +
      ((15) + (36) * T) * wU dQ k false 1
  | 2 => ((18)) * P1 dQ k 0 +
      ((28)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((21) + (54) * T) * wU dQ k false 1 +
      ((15) + (36) * T) * wU dQ k false 2
  | 3 => ((18)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((21) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B10_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((5)) * P1 dQ k 0 +
      ((1)) * 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((16) + (36) * T) * wU dQ k false 0
  | 1 => ((26)) * P1 dQ k 0 +
      ((5)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((4)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((20) + (54) * T) * wU dQ k false 0 +
      ((16) + (36) * T) * wU dQ k false 1
  | 2 => ((20)) * P1 dQ k 0 +
      ((26)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((20) + (54) * T) * wU dQ k false 1 +
      ((16) + (36) * T) * wU dQ k false 2
  | 3 => ((20)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((1)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((20) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B11_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((6)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((16) + (36) * T) * wU dQ k false 0
  | 1 => ((24)) * P1 dQ k 0 +
      ((6)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((20) + (54) * T) * wU dQ k false 0 +
      ((16) + (36) * T) * wU dQ k false 1
  | 2 => ((21)) * P1 dQ k 0 +
      ((24)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((6)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((20) + (54) * T) * wU dQ k false 1 +
      ((16) + (36) * T) * wU dQ k false 2
  | 3 => ((21)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((1)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((20) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B12_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((10)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((11) + (36) * T) * wU dQ k false 0
  | 1 => ((28)) * P1 dQ k 0 +
      ((10)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((2)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((25) + (54) * T) * wU dQ k false 0 +
      ((11) + (36) * T) * wU dQ k false 1
  | 2 => ((13)) * P1 dQ k 0 +
      ((28)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((8)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((25) + (54) * T) * wU dQ k false 1 +
      ((11) + (36) * T) * wU dQ k false 2
  | 3 => ((13)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((25) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B13_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((9)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((12) + (36) * T) * wU dQ k false 0
  | 1 => ((28)) * P1 dQ k 0 +
      ((9)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((24) + (54) * T) * wU dQ k false 0 +
      ((12) + (36) * T) * wU dQ k false 1
  | 2 => ((14)) * P1 dQ k 0 +
      ((28)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((24) + (54) * T) * wU dQ k false 1 +
      ((12) + (36) * T) * wU dQ k false 2
  | 3 => ((14)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((24) + (54) * T) * wU dQ k false 2
  | _ => 0

def W_B14_1 (T dQ k : ℚ) : ℕ → ℚ
  | 0 => ((9)) * P1 dQ k 0 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 0 +
      ((12) + (36) * T) * wU dQ k false 0
  | 1 => ((28)) * P1 dQ k 0 +
      ((9)) * P1 dQ k 1 +
      ((1)) * P2 dQ k 1 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 1 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 1 +
      ((24) + (54) * T) * wU dQ k false 0 +
      ((12) + (36) * T) * wU dQ k false 1
  | 2 => ((14)) * P1 dQ k 0 +
      ((28)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 1 +
      ((1)) * P2 dQ k 2 +
      ((7)) * 1 +
      ((3) + (6) * T) * wD dQ k 2 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 2 +
      ((24) + (54) * T) * wU dQ k false 1 +
      ((12) + (36) * T) * wU dQ k false 2
  | 3 => ((14)) * P1 dQ k 1 +
      ((2)) * P2 dQ k 2 +
      ((3)) * 1 +
      ((3) + (6) * T) * wD dQ k 3 +
      ((2) + (6) * T + (24) * T ^ 2) * wG dQ k 3 +
      ((24) + (54) * T) * wU dQ k false 2
  | _ => 0

theorem E_A0_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cA0 false k φ e.1).sum = ∑ i ∈ range 4, W_A0_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cA0, W_A0_0]
  ring

theorem E_A1_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cA1 false k φ e.1).sum = ∑ i ∈ range 4, W_A1_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cA1, W_A1_0]
  ring

theorem E_A2_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cA2 false k φ e.1).sum = ∑ i ∈ range 4, W_A2_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cA2, W_A2_0]
  ring

theorem E_A3_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cA3 false k φ e.1).sum = ∑ i ∈ range 4, W_A3_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cA3, W_A3_0]
  ring

theorem E_B0_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB0 false k φ e.1).sum = ∑ i ∈ range 4, W_B0_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB0, W_B0_0]
  ring

theorem E_B1_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB1 false k φ e.1).sum = ∑ i ∈ range 4, W_B1_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB1, W_B1_0]
  ring

theorem E_B2_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB2 false k φ e.1).sum = ∑ i ∈ range 4, W_B2_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB2, W_B2_0]
  ring

theorem E_B3_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB3 false k φ e.1).sum = ∑ i ∈ range 4, W_B3_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB3, W_B3_0]
  ring

theorem E_B4_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB4 false k φ e.1).sum = ∑ i ∈ range 4, W_B4_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB4, W_B4_0]
  ring

theorem E_B5_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB5 false k φ e.1).sum = ∑ i ∈ range 4, W_B5_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB5, W_B5_0]
  ring

theorem E_B6_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB6 false k φ e.1).sum = ∑ i ∈ range 4, W_B6_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB6, W_B6_0]
  ring

theorem E_B7_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB7 false k φ e.1).sum = ∑ i ∈ range 4, W_B7_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB7, W_B7_0]
  ring

theorem E_B8_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB8 false k φ e.1).sum = ∑ i ∈ range 4, W_B8_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB8, W_B8_0]
  ring

theorem E_B9_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB9 false k φ e.1).sum = ∑ i ∈ range 4, W_B9_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB9, W_B9_0]
  ring

theorem E_B10_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB10 false k φ e.1).sum = ∑ i ∈ range 4, W_B10_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB10, W_B10_0]
  ring

theorem E_B11_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB11 false k φ e.1).sum = ∑ i ∈ range 4, W_B11_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB11, W_B11_0]
  ring

theorem E_B12_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB12 false k φ e.1).sum = ∑ i ∈ range 4, W_B12_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB12, W_B12_0]
  ring

theorem E_B13_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB13 false k φ e.1).sum = ∑ i ∈ range 4, W_B13_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB13, W_B13_0]
  ring

theorem E_B14_0 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB14 false k φ e.1).sum = ∑ i ∈ range 4, W_B14_0 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB14, W_B14_0]
  ring

theorem E_A0_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cA0 true k φ e.1).sum = ∑ i ∈ range 4, W_A0_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cA0, W_A0_1]
  ring

theorem E_A1_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cA1 true k φ e.1).sum = ∑ i ∈ range 4, W_A1_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cA1, W_A1_1]
  ring

theorem E_A2_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cA2 true k φ e.1).sum = ∑ i ∈ range 4, W_A2_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cA2, W_A2_1]
  ring

theorem E_A3_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cA3 true k φ e.1).sum = ∑ i ∈ range 4, W_A3_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cA3, W_A3_1]
  ring

theorem E_B0_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB0 true k φ e.1).sum = ∑ i ∈ range 4, W_B0_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB0, W_B0_1]
  ring

theorem E_B1_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB1 true k φ e.1).sum = ∑ i ∈ range 4, W_B1_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB1, W_B1_1]
  ring

theorem E_B2_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB2 true k φ e.1).sum = ∑ i ∈ range 4, W_B2_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB2, W_B2_1]
  ring

theorem E_B3_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB3 true k φ e.1).sum = ∑ i ∈ range 4, W_B3_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB3, W_B3_1]
  ring

theorem E_B4_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB4 true k φ e.1).sum = ∑ i ∈ range 4, W_B4_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB4, W_B4_1]
  ring

theorem E_B5_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB5 true k φ e.1).sum = ∑ i ∈ range 4, W_B5_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB5, W_B5_1]
  ring

theorem E_B6_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB6 true k φ e.1).sum = ∑ i ∈ range 4, W_B6_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB6, W_B6_1]
  ring

theorem E_B7_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB7 true k φ e.1).sum = ∑ i ∈ range 4, W_B7_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB7, W_B7_1]
  ring

theorem E_B8_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB8 true k φ e.1).sum = ∑ i ∈ range 4, W_B8_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB8, W_B8_1]
  ring

theorem E_B9_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB9 true k φ e.1).sum = ∑ i ∈ range 4, W_B9_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB9, W_B9_1]
  ring

theorem E_B10_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB10 true k φ e.1).sum = ∑ i ∈ range 4, W_B10_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB10, W_B10_1]
  ring

theorem E_B11_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB11 true k φ e.1).sum = ∑ i ∈ range 4, W_B11_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB11, W_B11_1]
  ring

theorem E_B12_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB12 true k φ e.1).sum = ∑ i ∈ range 4, W_B12_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB12, W_B12_1]
  ring

theorem E_B13_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB13 true k φ e.1).sum = ∑ i ∈ range 4, W_B13_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB13, W_B13_1]
  ring

theorem E_B14_1 (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ cB14 true k φ e.1).sum = ∑ i ∈ range 4, W_B14_1 (t : ℚ) dQ k i * φ i := by
  simp [Spec.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, HK_K, Psel, List.length_cons, List.length_nil, List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero, P1_two, P1_three, P2_zero, P2_three, wU_three, wD_zero, cB14, W_B14_1]
  ring

theorem mixA_0_0 (T k : ℚ) (hT : 0 ≤ T) (hq : 9 * T + 17 - k ≠ 0) :
    (3 * T + 9 - k) / (9 * T + 17 - k) * (W_A0_0 T (3 * T + 3) (k - 5) 0 + W_A1_0 T (3 * T + 3) (k - 5) 0 + W_A2_0 T (3 * T + 3) (k - 5) 0) +
      2 * (k - 5) / (9 * T + 17 - k) * W_A3_0 T (3 * T + 3) (k - 6) 0 = WWs T k false 0 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  simp only [W_A0_0, W_A1_0, W_A2_0, W_A3_0, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) = D at hD ⊢
  generalize hQQ : (9 * T + 17 - k : ℚ) = Q at hq ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hQQ hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixA5_0_0 (T : ℚ) (hT : 0 ≤ T) :
    (W_A0_0 T (3 * T + 3) 0 0 + W_A1_0 T (3 * T + 3) 0 0 + W_A2_0 T (3 * T + 3) 0 0) / 3 = WWs T 5 false 0 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) (ne_of_gt (by linarith))
  simp only [W_A0_0, W_A1_0, W_A2_0, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) = D at hD ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixB_0_0 (T : ℚ) (hT : 0 ≤ T) :
    (W_B0_0 T (3 * T + 3) 0 0 + W_B1_0 T (3 * T + 3) 0 0 + W_B2_0 T (3 * T + 3) 0 0 + W_B3_0 T (3 * T + 3) 0 0 + W_B4_0 T (3 * T + 3) 0 0 + W_B5_0 T (3 * T + 3) 0 0 + W_B6_0 T (3 * T + 3) 0 0 + W_B7_0 T (3 * T + 3) 0 0 + W_B8_0 T (3 * T + 3) 0 0 + W_B9_0 T (3 * T + 3) 0 0 + W_B10_0 T (3 * T + 3) 0 0 + W_B11_0 T (3 * T + 3) 0 0 + W_B12_0 T (3 * T + 3) 0 0 + W_B13_0 T (3 * T + 3) 0 0 + W_B14_0 T (3 * T + 3) 0 0) / 15 = WW4 T false 0 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  simp only [W_B0_0, W_B1_0, W_B2_0, W_B3_0, W_B4_0, W_B5_0, W_B6_0, W_B7_0, W_B8_0, W_B9_0, W_B10_0, W_B11_0, W_B12_0, W_B13_0, W_B14_0, WW4, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hXX hYY hdd
  simp only [D2, D3]
  push_cast
  ring

theorem mixA_0_1 (T k : ℚ) (hT : 0 ≤ T) (hq : 9 * T + 17 - k ≠ 0) :
    (3 * T + 9 - k) / (9 * T + 17 - k) * (W_A0_0 T (3 * T + 3) (k - 5) 1 + W_A1_0 T (3 * T + 3) (k - 5) 1 + W_A2_0 T (3 * T + 3) (k - 5) 1) +
      2 * (k - 5) / (9 * T + 17 - k) * W_A3_0 T (3 * T + 3) (k - 6) 1 = WWs T k false 1 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  simp only [W_A0_0, W_A1_0, W_A2_0, W_A3_0, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) = D at hD ⊢
  generalize hQQ : (9 * T + 17 - k : ℚ) = Q at hq ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hQQ hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixA5_0_1 (T : ℚ) (hT : 0 ≤ T) :
    (W_A0_0 T (3 * T + 3) 0 1 + W_A1_0 T (3 * T + 3) 0 1 + W_A2_0 T (3 * T + 3) 0 1) / 3 = WWs T 5 false 1 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) (ne_of_gt (by linarith))
  simp only [W_A0_0, W_A1_0, W_A2_0, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) = D at hD ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixB_0_1 (T : ℚ) (hT : 0 ≤ T) :
    (W_B0_0 T (3 * T + 3) 0 1 + W_B1_0 T (3 * T + 3) 0 1 + W_B2_0 T (3 * T + 3) 0 1 + W_B3_0 T (3 * T + 3) 0 1 + W_B4_0 T (3 * T + 3) 0 1 + W_B5_0 T (3 * T + 3) 0 1 + W_B6_0 T (3 * T + 3) 0 1 + W_B7_0 T (3 * T + 3) 0 1 + W_B8_0 T (3 * T + 3) 0 1 + W_B9_0 T (3 * T + 3) 0 1 + W_B10_0 T (3 * T + 3) 0 1 + W_B11_0 T (3 * T + 3) 0 1 + W_B12_0 T (3 * T + 3) 0 1 + W_B13_0 T (3 * T + 3) 0 1 + W_B14_0 T (3 * T + 3) 0 1) / 15 = WW4 T false 1 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  simp only [W_B0_0, W_B1_0, W_B2_0, W_B3_0, W_B4_0, W_B5_0, W_B6_0, W_B7_0, W_B8_0, W_B9_0, W_B10_0, W_B11_0, W_B12_0, W_B13_0, W_B14_0, WW4, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hXX hYY hdd
  simp only [D2, D3]
  push_cast
  ring

theorem mixA_0_2 (T k : ℚ) (hT : 0 ≤ T) (hq : 9 * T + 17 - k ≠ 0) :
    (3 * T + 9 - k) / (9 * T + 17 - k) * (W_A0_0 T (3 * T + 3) (k - 5) 2 + W_A1_0 T (3 * T + 3) (k - 5) 2 + W_A2_0 T (3 * T + 3) (k - 5) 2) +
      2 * (k - 5) / (9 * T + 17 - k) * W_A3_0 T (3 * T + 3) (k - 6) 2 = WWs T k false 2 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  simp only [W_A0_0, W_A1_0, W_A2_0, W_A3_0, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) = D at hD ⊢
  generalize hQQ : (9 * T + 17 - k : ℚ) = Q at hq ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hQQ hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixA5_0_2 (T : ℚ) (hT : 0 ≤ T) :
    (W_A0_0 T (3 * T + 3) 0 2 + W_A1_0 T (3 * T + 3) 0 2 + W_A2_0 T (3 * T + 3) 0 2) / 3 = WWs T 5 false 2 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) (ne_of_gt (by linarith))
  simp only [W_A0_0, W_A1_0, W_A2_0, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) = D at hD ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixB_0_2 (T : ℚ) (hT : 0 ≤ T) :
    (W_B0_0 T (3 * T + 3) 0 2 + W_B1_0 T (3 * T + 3) 0 2 + W_B2_0 T (3 * T + 3) 0 2 + W_B3_0 T (3 * T + 3) 0 2 + W_B4_0 T (3 * T + 3) 0 2 + W_B5_0 T (3 * T + 3) 0 2 + W_B6_0 T (3 * T + 3) 0 2 + W_B7_0 T (3 * T + 3) 0 2 + W_B8_0 T (3 * T + 3) 0 2 + W_B9_0 T (3 * T + 3) 0 2 + W_B10_0 T (3 * T + 3) 0 2 + W_B11_0 T (3 * T + 3) 0 2 + W_B12_0 T (3 * T + 3) 0 2 + W_B13_0 T (3 * T + 3) 0 2 + W_B14_0 T (3 * T + 3) 0 2) / 15 = WW4 T false 2 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  simp only [W_B0_0, W_B1_0, W_B2_0, W_B3_0, W_B4_0, W_B5_0, W_B6_0, W_B7_0, W_B8_0, W_B9_0, W_B10_0, W_B11_0, W_B12_0, W_B13_0, W_B14_0, WW4, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hXX hYY hdd
  simp only [D2, D3]
  push_cast
  ring

theorem mixA_0_3 (T k : ℚ) (hT : 0 ≤ T) (hq : 9 * T + 17 - k ≠ 0) :
    (3 * T + 9 - k) / (9 * T + 17 - k) * (W_A0_0 T (3 * T + 3) (k - 5) 3 + W_A1_0 T (3 * T + 3) (k - 5) 3 + W_A2_0 T (3 * T + 3) (k - 5) 3) +
      2 * (k - 5) / (9 * T + 17 - k) * W_A3_0 T (3 * T + 3) (k - 6) 3 = WWs T k false 3 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  simp only [W_A0_0, W_A1_0, W_A2_0, W_A3_0, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) = D at hD ⊢
  generalize hQQ : (9 * T + 17 - k : ℚ) = Q at hq ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hQQ hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixA5_0_3 (T : ℚ) (hT : 0 ≤ T) :
    (W_A0_0 T (3 * T + 3) 0 3 + W_A1_0 T (3 * T + 3) 0 3 + W_A2_0 T (3 * T + 3) 0 3) / 3 = WWs T 5 false 3 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) (ne_of_gt (by linarith))
  simp only [W_A0_0, W_A1_0, W_A2_0, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) = D at hD ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixB_0_3 (T : ℚ) (hT : 0 ≤ T) :
    (W_B0_0 T (3 * T + 3) 0 3 + W_B1_0 T (3 * T + 3) 0 3 + W_B2_0 T (3 * T + 3) 0 3 + W_B3_0 T (3 * T + 3) 0 3 + W_B4_0 T (3 * T + 3) 0 3 + W_B5_0 T (3 * T + 3) 0 3 + W_B6_0 T (3 * T + 3) 0 3 + W_B7_0 T (3 * T + 3) 0 3 + W_B8_0 T (3 * T + 3) 0 3 + W_B9_0 T (3 * T + 3) 0 3 + W_B10_0 T (3 * T + 3) 0 3 + W_B11_0 T (3 * T + 3) 0 3 + W_B12_0 T (3 * T + 3) 0 3 + W_B13_0 T (3 * T + 3) 0 3 + W_B14_0 T (3 * T + 3) 0 3) / 15 = WW4 T false 3 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  simp only [W_B0_0, W_B1_0, W_B2_0, W_B3_0, W_B4_0, W_B5_0, W_B6_0, W_B7_0, W_B8_0, W_B9_0, W_B10_0, W_B11_0, W_B12_0, W_B13_0, W_B14_0, WW4, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hXX hYY hdd
  simp only [D2, D3]
  push_cast
  ring

theorem mixA_1_0 (T k : ℚ) (hT : 0 ≤ T) (hq : 9 * T + 17 - k ≠ 0) :
    (3 * T + 9 - k) / (9 * T + 17 - k) * (W_A0_1 T (3 * T + 3) (k - 5) 0 + W_A1_1 T (3 * T + 3) (k - 5) 0 + W_A2_1 T (3 * T + 3) (k - 5) 0) +
      2 * (k - 5) / (9 * T + 17 - k) * W_A3_1 T (3 * T + 3) (k - 6) 0 = WWs T k true 0 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  simp only [W_A0_1, W_A1_1, W_A2_1, W_A3_1, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) = D at hD ⊢
  generalize hQQ : (9 * T + 17 - k : ℚ) = Q at hq ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hQQ hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixA5_1_0 (T : ℚ) (hT : 0 ≤ T) :
    (W_A0_1 T (3 * T + 3) 0 0 + W_A1_1 T (3 * T + 3) 0 0 + W_A2_1 T (3 * T + 3) 0 0) / 3 = WWs T 5 true 0 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) (ne_of_gt (by linarith))
  simp only [W_A0_1, W_A1_1, W_A2_1, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) = D at hD ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixB_1_0 (T : ℚ) (hT : 0 ≤ T) :
    (W_B0_1 T (3 * T + 3) 0 0 + W_B1_1 T (3 * T + 3) 0 0 + W_B2_1 T (3 * T + 3) 0 0 + W_B3_1 T (3 * T + 3) 0 0 + W_B4_1 T (3 * T + 3) 0 0 + W_B5_1 T (3 * T + 3) 0 0 + W_B6_1 T (3 * T + 3) 0 0 + W_B7_1 T (3 * T + 3) 0 0 + W_B8_1 T (3 * T + 3) 0 0 + W_B9_1 T (3 * T + 3) 0 0 + W_B10_1 T (3 * T + 3) 0 0 + W_B11_1 T (3 * T + 3) 0 0 + W_B12_1 T (3 * T + 3) 0 0 + W_B13_1 T (3 * T + 3) 0 0 + W_B14_1 T (3 * T + 3) 0 0) / 15 = WW4 T true 0 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  simp only [W_B0_1, W_B1_1, W_B2_1, W_B3_1, W_B4_1, W_B5_1, W_B6_1, W_B7_1, W_B8_1, W_B9_1, W_B10_1, W_B11_1, W_B12_1, W_B13_1, W_B14_1, WW4, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hXX hYY hdd
  simp only [D2, D3]
  push_cast
  ring

theorem mixA_1_1 (T k : ℚ) (hT : 0 ≤ T) (hq : 9 * T + 17 - k ≠ 0) :
    (3 * T + 9 - k) / (9 * T + 17 - k) * (W_A0_1 T (3 * T + 3) (k - 5) 1 + W_A1_1 T (3 * T + 3) (k - 5) 1 + W_A2_1 T (3 * T + 3) (k - 5) 1) +
      2 * (k - 5) / (9 * T + 17 - k) * W_A3_1 T (3 * T + 3) (k - 6) 1 = WWs T k true 1 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  simp only [W_A0_1, W_A1_1, W_A2_1, W_A3_1, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) = D at hD ⊢
  generalize hQQ : (9 * T + 17 - k : ℚ) = Q at hq ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hQQ hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixA5_1_1 (T : ℚ) (hT : 0 ≤ T) :
    (W_A0_1 T (3 * T + 3) 0 1 + W_A1_1 T (3 * T + 3) 0 1 + W_A2_1 T (3 * T + 3) 0 1) / 3 = WWs T 5 true 1 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) (ne_of_gt (by linarith))
  simp only [W_A0_1, W_A1_1, W_A2_1, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) = D at hD ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixB_1_1 (T : ℚ) (hT : 0 ≤ T) :
    (W_B0_1 T (3 * T + 3) 0 1 + W_B1_1 T (3 * T + 3) 0 1 + W_B2_1 T (3 * T + 3) 0 1 + W_B3_1 T (3 * T + 3) 0 1 + W_B4_1 T (3 * T + 3) 0 1 + W_B5_1 T (3 * T + 3) 0 1 + W_B6_1 T (3 * T + 3) 0 1 + W_B7_1 T (3 * T + 3) 0 1 + W_B8_1 T (3 * T + 3) 0 1 + W_B9_1 T (3 * T + 3) 0 1 + W_B10_1 T (3 * T + 3) 0 1 + W_B11_1 T (3 * T + 3) 0 1 + W_B12_1 T (3 * T + 3) 0 1 + W_B13_1 T (3 * T + 3) 0 1 + W_B14_1 T (3 * T + 3) 0 1) / 15 = WW4 T true 1 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  simp only [W_B0_1, W_B1_1, W_B2_1, W_B3_1, W_B4_1, W_B5_1, W_B6_1, W_B7_1, W_B8_1, W_B9_1, W_B10_1, W_B11_1, W_B12_1, W_B13_1, W_B14_1, WW4, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hXX hYY hdd
  simp only [D2, D3]
  push_cast
  ring

theorem mixA_1_2 (T k : ℚ) (hT : 0 ≤ T) (hq : 9 * T + 17 - k ≠ 0) :
    (3 * T + 9 - k) / (9 * T + 17 - k) * (W_A0_1 T (3 * T + 3) (k - 5) 2 + W_A1_1 T (3 * T + 3) (k - 5) 2 + W_A2_1 T (3 * T + 3) (k - 5) 2) +
      2 * (k - 5) / (9 * T + 17 - k) * W_A3_1 T (3 * T + 3) (k - 6) 2 = WWs T k true 2 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  simp only [W_A0_1, W_A1_1, W_A2_1, W_A3_1, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) = D at hD ⊢
  generalize hQQ : (9 * T + 17 - k : ℚ) = Q at hq ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hQQ hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixA5_1_2 (T : ℚ) (hT : 0 ≤ T) :
    (W_A0_1 T (3 * T + 3) 0 2 + W_A1_1 T (3 * T + 3) 0 2 + W_A2_1 T (3 * T + 3) 0 2) / 3 = WWs T 5 true 2 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) (ne_of_gt (by linarith))
  simp only [W_A0_1, W_A1_1, W_A2_1, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) = D at hD ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixB_1_2 (T : ℚ) (hT : 0 ≤ T) :
    (W_B0_1 T (3 * T + 3) 0 2 + W_B1_1 T (3 * T + 3) 0 2 + W_B2_1 T (3 * T + 3) 0 2 + W_B3_1 T (3 * T + 3) 0 2 + W_B4_1 T (3 * T + 3) 0 2 + W_B5_1 T (3 * T + 3) 0 2 + W_B6_1 T (3 * T + 3) 0 2 + W_B7_1 T (3 * T + 3) 0 2 + W_B8_1 T (3 * T + 3) 0 2 + W_B9_1 T (3 * T + 3) 0 2 + W_B10_1 T (3 * T + 3) 0 2 + W_B11_1 T (3 * T + 3) 0 2 + W_B12_1 T (3 * T + 3) 0 2 + W_B13_1 T (3 * T + 3) 0 2 + W_B14_1 T (3 * T + 3) 0 2) / 15 = WW4 T true 2 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  simp only [W_B0_1, W_B1_1, W_B2_1, W_B3_1, W_B4_1, W_B5_1, W_B6_1, W_B7_1, W_B8_1, W_B9_1, W_B10_1, W_B11_1, W_B12_1, W_B13_1, W_B14_1, WW4, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hXX hYY hdd
  simp only [D2, D3]
  push_cast
  ring

theorem mixA_1_3 (T k : ℚ) (hT : 0 ≤ T) (hq : 9 * T + 17 - k ≠ 0) :
    (3 * T + 9 - k) / (9 * T + 17 - k) * (W_A0_1 T (3 * T + 3) (k - 5) 3 + W_A1_1 T (3 * T + 3) (k - 5) 3 + W_A2_1 T (3 * T + 3) (k - 5) 3) +
      2 * (k - 5) / (9 * T + 17 - k) * W_A3_1 T (3 * T + 3) (k - 6) 3 = WWs T k true 3 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) hq
  simp only [W_A0_1, W_A1_1, W_A2_1, W_A3_1, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - k) : ℚ) = D at hD ⊢
  generalize hQQ : (9 * T + 17 - k : ℚ) = Q at hq ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hQQ hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixA5_1_3 (T : ℚ) (hT : 0 ≤ T) :
    (W_A0_1 T (3 * T + 3) 0 3 + W_A1_1 T (3 * T + 3) 0 3 + W_A2_1 T (3 * T + 3) 0 3) / 3 = WWs T 5 true 3 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6) (ne_of_gt (by linarith))
  simp only [W_A0_1, W_A1_1, W_A2_1, WWs, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hDD : (12 * (T + 1) * (3 * T + 1) * (3 * T + 2) * (9 * T + 17 - 5) : ℚ) = D at hD ⊢
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hDD hXX hYY hdd
  simp only [WWsN, poly, uni, ev, D2, D3]
  push_cast
  ring

theorem mixB_1_3 (T : ℚ) (hT : 0 ≤ T) :
    (W_B0_1 T (3 * T + 3) 0 3 + W_B1_1 T (3 * T + 3) 0 3 + W_B2_1 T (3 * T + 3) 0 3 + W_B3_1 T (3 * T + 3) 0 3 + W_B4_1 T (3 * T + 3) 0 3 + W_B5_1 T (3 * T + 3) 0 3 + W_B6_1 T (3 * T + 3) 0 3 + W_B7_1 T (3 * T + 3) 0 3 + W_B8_1 T (3 * T + 3) 0 3 + W_B9_1 T (3 * T + 3) 0 3 + W_B10_1 T (3 * T + 3) 0 3 + W_B11_1 T (3 * T + 3) 0 3 + W_B12_1 T (3 * T + 3) 0 3 + W_B13_1 T (3 * T + 3) 0 3 + W_B14_1 T (3 * T + 3) 0 3) / 15 = WW4 T true 3 := by
  have h1 : (3 * T + 3 : ℚ) ≠ 0 := by linarith
  have h2 : (3 * T + 3 - 1 : ℚ) ≠ 0 := by linarith
  have h3 : (3 * T + 3 - 2 : ℚ) ≠ 0 := by linarith
  have h4 : (T + 1 : ℚ) ≠ 0 := by linarith
  have h5 : (3 * T + 1 : ℚ) ≠ 0 := by linarith
  have h6 : (3 * T + 2 : ℚ) ≠ 0 := by linarith
  have hX : D2 (3 * T + 3) ≠ 0 := by unfold D2; exact mul_ne_zero h1 h2
  have hY : D3 (3 * T + 3) ≠ 0 := by unfold D3; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  simp only [W_B0_1, W_B1_1, W_B2_1, W_B3_1, W_B4_1, W_B5_1, W_B6_1, W_B7_1, W_B8_1, W_B9_1, W_B10_1, W_B11_1, W_B12_1, W_B13_1, W_B14_1, WW4, wG, wU, wD, P1, P2, F1, F2, F3]
  generalize hXX : D2 (3 * T + 3) = X at hX ⊢
  generalize hYY : D3 (3 * T + 3) = Y at hY ⊢
  generalize hdd : (3 * T + 3 : ℚ) = dd at h1 ⊢
  field_simp
  subst hXX hYY hdd
  simp only [D2, D3]
  push_cast
  ring

/-- The `A` states by index. -/
def cAf : ℕ → ℕ → Bool
  | 0 => cA0
  | 1 => cA1
  | 2 => cA2
  | _ => cA3

def WAf : Bool → ℕ → ℚ → ℚ → ℚ → ℕ → ℚ
  | false, 0 => W_A0_0
  | false, 1 => W_A1_0
  | false, 2 => W_A2_0
  | false, _ => W_A3_0
  | true, 0 => W_A0_1
  | true, 1 => W_A1_1
  | true, 2 => W_A2_1
  | true, _ => W_A3_1

theorem E_Af (uO : Bool) (j : ℕ) (hj : j < 4) (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ (cAf j) uO k φ e.1).sum = ∑ i ∈ range 4, WAf uO j (t : ℚ) dQ k i * φ i := by
  cases uO <;> interval_cases j
  · exact E_A0_0 t dQ k φ
  · exact E_A1_0 t dQ k φ
  · exact E_A2_0 t dQ k φ
  · exact E_A3_0 t dQ k φ
  · exact E_A0_1 t dQ k φ
  · exact E_A1_1 t dQ k φ
  · exact E_A2_1 t dQ k φ
  · exact E_A3_1 t dQ k φ

theorem sppA (j : ℕ) (hj : j < 4) : ∑ i ∈ range 7, (cAf j i).toNat = if j = 3 then 6 else 5 := by
  interval_cases j <;> simp [sum_range_succ, cAf, cA0, cA1, cA2, cA3]

/-- The `B` states by index. -/
def cBf : ℕ → ℕ → Bool
  | 0 => cB0
  | 1 => cB1
  | 2 => cB2
  | 3 => cB3
  | 4 => cB4
  | 5 => cB5
  | 6 => cB6
  | 7 => cB7
  | 8 => cB8
  | 9 => cB9
  | 10 => cB10
  | 11 => cB11
  | 12 => cB12
  | 13 => cB13
  | _ => cB14

def WBf : Bool → ℕ → ℚ → ℚ → ℚ → ℕ → ℚ
  | false, 0 => W_B0_0
  | false, 1 => W_B1_0
  | false, 2 => W_B2_0
  | false, 3 => W_B3_0
  | false, 4 => W_B4_0
  | false, 5 => W_B5_0
  | false, 6 => W_B6_0
  | false, 7 => W_B7_0
  | false, 8 => W_B8_0
  | false, 9 => W_B9_0
  | false, 10 => W_B10_0
  | false, 11 => W_B11_0
  | false, 12 => W_B12_0
  | false, 13 => W_B13_0
  | false, _ => W_B14_0
  | true, 0 => W_B0_1
  | true, 1 => W_B1_1
  | true, 2 => W_B2_1
  | true, 3 => W_B3_1
  | true, 4 => W_B4_1
  | true, 5 => W_B5_1
  | true, 6 => W_B6_1
  | true, 7 => W_B7_1
  | true, 8 => W_B8_1
  | true, 9 => W_B9_1
  | true, 10 => W_B10_1
  | true, 11 => W_B11_1
  | true, 12 => W_B12_1
  | true, 13 => W_B13_1
  | true, _ => W_B14_1

theorem E_Bf (uO : Bool) (j : ℕ) (hj : j < 15) (t : ℕ) (dQ k : ℚ) (φ : ℕ → ℚ) :
    ((Spec.table 4).map fun e => (((e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2 : ℤ)) : ℚ) *
      HK dQ (cBf j) uO k φ e.1).sum = ∑ i ∈ range 4, WBf uO j (t : ℚ) dQ k i * φ i := by
  cases uO <;> interval_cases j
  · exact E_B0_0 t dQ k φ
  · exact E_B1_0 t dQ k φ
  · exact E_B2_0 t dQ k φ
  · exact E_B3_0 t dQ k φ
  · exact E_B4_0 t dQ k φ
  · exact E_B5_0 t dQ k φ
  · exact E_B6_0 t dQ k φ
  · exact E_B7_0 t dQ k φ
  · exact E_B8_0 t dQ k φ
  · exact E_B9_0 t dQ k φ
  · exact E_B10_0 t dQ k φ
  · exact E_B11_0 t dQ k φ
  · exact E_B12_0 t dQ k φ
  · exact E_B13_0 t dQ k φ
  · exact E_B14_0 t dQ k φ
  · exact E_B0_1 t dQ k φ
  · exact E_B1_1 t dQ k φ
  · exact E_B2_1 t dQ k φ
  · exact E_B3_1 t dQ k φ
  · exact E_B4_1 t dQ k φ
  · exact E_B5_1 t dQ k φ
  · exact E_B6_1 t dQ k φ
  · exact E_B7_1 t dQ k φ
  · exact E_B8_1 t dQ k φ
  · exact E_B9_1 t dQ k φ
  · exact E_B10_1 t dQ k φ
  · exact E_B11_1 t dQ k φ
  · exact E_B12_1 t dQ k φ
  · exact E_B13_1 t dQ k φ
  · exact E_B14_1 t dQ k φ

theorem sppB (j : ℕ) (hj : j < 15) : ∑ i ∈ range 7, (cBf j i).toNat = 4 := by
  interval_cases j <;> simp [sum_range_succ, cBf, cB0, cB1, cB2, cB3, cB4, cB5, cB6, cB7, cB8, cB9, cB10, cB11, cB12, cB13, cB14]

theorem mixA_f (uO : Bool) (i : ℕ) (hi : i < 4) (T k : ℚ) (hT : 0 ≤ T) (hq : 9 * T + 17 - k ≠ 0) :
    (3 * T + 9 - k) / (9 * T + 17 - k) * (WAf uO 0 T (3 * T + 3) (k - 5) i + WAf uO 1 T (3 * T + 3) (k - 5) i +
      WAf uO 2 T (3 * T + 3) (k - 5) i) + 2 * (k - 5) / (9 * T + 17 - k) * WAf uO 3 T (3 * T + 3) (k - 6) i =
      WWs T k uO i := by
  cases uO <;> interval_cases i
  · exact mixA_0_0 T k hT hq
  · exact mixA_0_1 T k hT hq
  · exact mixA_0_2 T k hT hq
  · exact mixA_0_3 T k hT hq
  · exact mixA_1_0 T k hT hq
  · exact mixA_1_1 T k hT hq
  · exact mixA_1_2 T k hT hq
  · exact mixA_1_3 T k hT hq

theorem mixA5_f (uO : Bool) (i : ℕ) (hi : i < 4) (T : ℚ) (hT : 0 ≤ T) :
    (∑ j ∈ range 3, WAf uO j T (3 * T + 3) 0 i) / 3 = WWs T 5 uO i := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  cases uO <;> interval_cases i
  · exact mixA5_0_0 T hT
  · exact mixA5_0_1 T hT
  · exact mixA5_0_2 T hT
  · exact mixA5_0_3 T hT
  · exact mixA5_1_0 T hT
  · exact mixA5_1_1 T hT
  · exact mixA5_1_2 T hT
  · exact mixA5_1_3 T hT

theorem mixB_f (uO : Bool) (i : ℕ) (hi : i < 4) (T : ℚ) (hT : 0 ≤ T) :
    (∑ j ∈ range 15, WBf uO j T (3 * T + 3) 0 i) / 15 = WW4 T uO i := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  cases uO <;> interval_cases i
  · exact mixB_0_0 T hT
  · exact mixB_0_1 T hT
  · exact mixB_0_2 T hT
  · exact mixB_0_3 T hT
  · exact mixB_1_0 T hT
  · exact mixB_1_1 T hT
  · exact mixB_1_2 T hT
  · exact mixB_1_3 T hT

end Tuza32.Margin.C4
