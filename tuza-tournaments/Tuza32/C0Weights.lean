module

public import Tuza32.MarginStates
public import Tuza32.DesignSpec

@[expose] public section

/-!
# Tuza 32, `n ≡ 0 (mod 12)`: weights of the dipole patterns and the tripole mixture

Paper: Lemma D (tuza32-w5-opus-redesign/RESULT.md; read tuza32-w6-sol-read/REVIEW.md), the family
`F(n)` and symb.py (tuza32-w6-opus-general/RESULT.md §2; tuza32-w7-sol-read/REVIEW.md), the type
counts (tuza32-w11-opus-lower/RESULT.md §2; tuza32-w12-sol-read/REVIEW.md).

For `n = 12t + 24` the design has one tripole (pairs `0, 1, 2`) and `d = 3t + 4` dipoles. The
minimum-cost states of Lemma D send `κ' = κ - spp` dipoles wholly to `O` (`κ = ⌊a/2⌋ - d`), where the
tripole sends `spp` pairs to `O`: either two pairs (`{1,2}`, `{0,2}`, `{0,1}`, each with `κ' = κ - 2`)
or, when `κ ≥ 3`, all three (`κ' = κ - 3`). The state measure is uniform over full states, which
weights the all-three tripole state by `2(κ-2)/(d-κ+3)` relative to each two-pair state.

* `wPat s c d κ'`: the law of the number of `O`-labels among the dipole labels of a triangle with
  `s` dipole labels on `c` distinct dipoles (`wP0`, `wP1`, `wP2` (two labels of one dipole), `wP11`,
  `wD` (`[2,1]`), `wG` (`[1,1,1]`)).
* `fixO k S uO`: the number of `O`-labels among `u` and the tripole labels of a triangle of type `k`
  when the tripole sends the pairs `S` to `O`.
* `Gk k uO d κ φ`: `(d-κ+3)/C(d,κ-2)/2^d` times the weighted state sum of `φ(#O-labels)` over a
  triangle of type `k`.
-/

open Finset

noncomputable section

namespace Tuza32.Margin.C0

open Tuza32.Margin Tuza32.Spec

/-- One dipole label. -/
def wP1 (d κ : ℚ) : ℕ → ℚ
  | 0 => (d - κ) / (2 * d)
  | 1 => (d - κ) / (2 * d) + κ / d
  | _ => 0

/-- Two labels of one dipole, on different pairs. -/
def wP2 (d κ : ℚ) : ℕ → ℚ
  | 1 => (d - κ) / d
  | 2 => κ / d
  | _ => 0

/-- Two labels on different dipoles. -/
def wP11 (d κ : ℚ) : ℕ → ℚ
  | 0 => F2 d κ 0 / 4 / D2 d
  | 1 => (F2 d κ 0 / 2 + F2 d κ 1) / D2 d
  | 2 => (F2 d κ 0 / 4 + F2 d κ 1 + F2 d κ 2) / D2 d
  | _ => 0

/-- No dipole label. -/
def wP0 : ℕ → ℚ
  | 0 => 1
  | _ => 0

/-- The law of the dipole part by (number of dipole labels, number of distinct dipoles). -/
def wPat (s c : ℕ) (d κ : ℚ) : ℕ → ℚ :=
  if s = 1 then wP1 d κ else if s = 2 then (if c = 1 then wP2 d κ else wP11 d κ)
  else if s = 3 then (if c = 3 then wG d κ else wD d κ) else wP0

/-- `O`-labels among `u` and the tripole labels of a triangle of type `k`. -/
def fixO (k : Key) (S : Finset ℕ) (uO : Bool) : ℕ :=
  (if k.2.1 && uO then 1 else 0) + (k.1.filter (· ∈ S)).card

def Sa : Finset ℕ := {1, 2}
def Sb : Finset ℕ := {0, 2}
def Sc : Finset ℕ := {0, 1}
def S3 : Finset ℕ := {0, 1, 2}

/-- The dipole-averaged state sum of one tripole state. -/
def innerS (k : Key) (S : Finset ℕ) (uO : Bool) (d κ : ℚ) (φ : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range 4, wPat k.2.2.sum (Multiset.card k.2.2) d κ j * φ (fixO k S uO + j)

/-- The tripole mixture (scaled by `d - κ + 3`). -/
def Gk (k : Key) (uO : Bool) (d κ : ℚ) (φ : ℕ → ℚ) : ℚ :=
  4 * (d - κ + 3) * (innerS k Sa uO d (κ - 2) φ + innerS k Sb uO d (κ - 2) φ +
    innerS k Sc uO d (κ - 2) φ) + 8 * (κ - 2) * innerS k S3 uO d (κ - 3) φ

/-- `12 (d - κ + 3) + 8 (κ - 2)`: the total scaled weight. -/
def Qd (d κ : ℚ) : ℚ := 12 * (d - κ + 3) + 8 * (κ - 2)

/-- The value of a table entry at `t`. -/
def val (t : ℤ) (e : Key × ℤ × ℤ × ℤ) : ℤ := e.2.1 + e.2.2.1 * t + e.2.2.2 * t ^ 2

end Tuza32.Margin.C0

end
