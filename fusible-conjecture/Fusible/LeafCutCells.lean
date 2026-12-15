-- `LeafCutCells`: the leaf `L_cutpull.CutCells` of `CutPull`.
module

public import Fusible.CutPull

@[expose] public section

/-! # `L_cutpull.CutCells`

`cutCells_proved : FirstCells → CaseCut → L_cutpull.CutCells` uses two hypotheses.

* `FirstCells`: the first source cell is a translate `𝒞(a,0)` after `p*`
  strict steps, the second input reaches `a+1+ρ` in `q* < p*` strict steps, `a ∈ G_{f₁}`
  with `p*+f₁ = d₁ = ν(ξ) ≤ k`, and `0 < ρ < b_{f₁+1}`.
* `CaseCut`: the cut `C' = p*+j*` with an occupied `Z > a` on
  grid `j* < f₁`, `Z-a < b_{j*}`, the stage of the lowered second input, `Z+1 ≤ R+ξ`, and
  the two cases (case 1: the shortened prefix `ξ-δ ≥ 0` on grid `C' ≥ H` with its walk
  to `𝒞(Z,i)`; case 2: `C' = H`, `ξ = δ`, Visit B data).

Proved here from those (no walk argument needed):
* `limit_by_adjacency`: `Z` is a limit, since a successor on grid `j*` has
  predecessor distance at least `b_{j*}` while the occupied `a` lies within `b_{j*}` below.
* `Z ∈ G_{f₁}` from `j* < f₁`; `δ`;
* the lowered second input `R+(ξ-δ)` on grid `C'` (both cases);
* case 1's `C' < k` and the bounds `ξ-δ < θ < ξ-δ+b_{C'}` of `Proper θ (ξ-δ) H C'`, using `b_k ≤ b_{d₁} ≤ 2^{-p*}(Z-a)`.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_cutcells
open FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
noncomputable section

/-- **Limit by adjacency.** An occupied `Z` on grid `j` with an occupied
`a ≥ 1` in `[Z - b_j, Z)` is a limit: a successor `Z = S y` has `a ≤ y`, so its gap
`b_{h(y)+1} = Z - y < b_j`, hence `Z` lies on grid `h(Z) - 1`, which no successor does. -/
theorem limit_by_adjacency {a Z : ℚ} {j : ℕ} (fa : IsFusible a) (one : 1 ≤ a)
    (fZ : IsFusible Z) (aZ : a < Z) (gZ : EnxLimit.Grid Z j) (small : Z - a < bit j) :
    Limit Z := by
  refine ⟨fZ, by linarith, ?_⟩
  rintro ⟨y, fy, eq⟩
  have gap : gapOf y = bit (hmax y + 1) := by unfold gapOf bit; rfl
  have ay : a ≤ y := by
    by_contra! lt
    refine (succ_eq fy).2 a fa ⟨lt, ?_⟩
    have : a < y + gapOf y := eq ▸ aZ
    unfold gapOf at this
    exact this
  have jy : j ≤ hmax y := by
    by_contra! big
    have := bit_le (show hmax y + 1 ≤ j by omega)
    linarith
  have hZ : hmax Z = hmax y + 1 := by rw [eq]; exact hmax_succ fy
  exact RunLow32.not_succ_of_grid hZ (gUp gZ jy) ⟨y, fy, eq⟩

/-- **Hypothesis FirstCells.** Same antecedents as `L_cutpull.CutCells`.
The first source cell is a translate, `StrictLag (V-u+ξ) p* a 0`; the second input reaches
its first pure cell `a+1+ρ` in `q* < p*` strict steps; `a ∈ G_{f₁}` with
`p*+f₁ = ν(ξ) ≤ k` (stated as `≤ k`); and `0 < ρ < b_{f₁+1}` (mark counting). -/
def FirstCells : Prop := ∀ {C n K k l D : ℕ} {P v F g θ X V ξ : ℚ},
  Integration.Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = Integration.tail P v g n →
  Integration.Proper θ ξ (hmax g) k → 0 < ξ → InfiniteLeftRank (V-bit (hmax g)+ξ) →
  Integration.VisitA (V-bit (hmax g)+ξ) (ref P v n-θ+ξ) →
  ∃ (a ρ : ℚ) (f p q : ℕ),
    StrictLag (V-bit (hmax g)+ξ) p a 0 ∧
    InteriorPrefix (ref P v n-θ+ξ) q (a+1+ρ) ∧ q < p ∧
    EnxLimit.Grid a f ∧ p+f ≤ k ∧ 0 < ρ ∧ ρ < bit (f+1)

/-- **Hypothesis CaseCut.** The antecedents of `CutCells` plus
the `FirstCells` data. With `δ = 2^{-p*}(b_{j*}-(Z-a))`: an occupied `Z > a` on grid
`j* < f₁` with `Z-a < b_{j*}` (case 1: `Z = z`, `j* = m'`; case 2: `j* = H-p*`,
`Z = Up(a,b_{j*})`); the second input is at least `Z+1`; the lowered second
input `R+(ξ-δ)` has stage at least `Z`; and
case 1: `H ≤ C'`, the shortened prefix `ξ-δ ≥ 0` lies on grid `C'`, keeps
infinite rank, and reaches the lower edge `𝒞(Z, j*-h(Z)-1)` after `p*-1` steps; or
case 2: `C' = H`, `ξ = δ`, `V-u` has a strict lag `p*`, and `V` has stage
at least `Z`. -/
def CaseCut : Prop := ∀ {C n K k l D : ℕ} {P v F g θ X V ξ a ρ : ℚ} {f p q : ℕ},
  Integration.Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = Integration.tail P v g n →
  Integration.Proper θ ξ (hmax g) k → 0 < ξ → InfiniteLeftRank (V-bit (hmax g)+ξ) →
  Integration.VisitA (V-bit (hmax g)+ξ) (ref P v n-θ+ξ) →
  StrictLag (V-bit (hmax g)+ξ) p a 0 → InteriorPrefix (ref P v n-θ+ξ) q (a+1+ρ) → q < p →
  EnxLimit.Grid a f → p+f ≤ k → 0 < ρ → ρ < bit (f+1) →
  ∃ (Z : ℚ) (j : ℕ), IsFusible Z ∧ a < Z ∧ EnxLimit.Grid Z j ∧ j < f ∧ Z-a < bit j ∧
    Z+1 ≤ ref P v n-θ+ξ ∧
    (∃ b : OmegaBase, b.val = Z ∧
      OrderedOmegaDerivative b (ref P v n-θ+(ξ-bit p*(bit j-(Z-a))))) ∧
    ((hmax g ≤ p+j ∧ 0 ≤ ξ-bit p*(bit j-(Z-a)) ∧
        EnxLimit.Grid (ξ-bit p*(bit j-(Z-a))) (p+j) ∧
        InfiniteLeftRank (V-bit (hmax g)+(ξ-bit p*(bit j-(Z-a)))) ∧
        ∃ i, j = hmax Z+1+i ∧
          CellTrace 1 (V-bit (hmax g)+(ξ-bit p*(bit j-(Z-a)))) (p-1) (cellR Z i)) ∨
      (p+j = hmax g ∧ ξ = bit p*(bit j-(Z-a)) ∧ (∃ A i, StrictLag (V-bit (hmax g)) p A i) ∧
        ∃ b : OmegaBase, b.val = Z ∧ OrderedOmegaDerivative b V))

/-- **CutCells, under `FirstCells` and `CaseCut`.** -/
theorem cutCells_proved (first : FirstCells) (cut : CaseCut) : L_cutpull.CutCells := by
  intro C n K k l D P v F g θ X V ξ z h eq proper pos inf visit
  obtain ⟨a, ρ, f, p, q, source, target, order, ga, pf, rise, ρlt⟩ :=
    first z h eq proper pos inf visit
  obtain ⟨Z, j, fZ, aZ, gZ, jf, small, top, stage, cases⟩ :=
    cut z h eq proper pos inf visit source target order ga pf rise ρlt
  have gZf : EnxLimit.Grid Z f := gUp gZ jf.le
  have lim : Limit Z := limit_by_adjacency source.1 source.2.1 fZ aZ gZ small
  obtain ⟨gap, -⟩ := PullBack.gap_exceeds_two_rho ga gZf aZ ρlt
  have Rg := h.R_grid
  have aligned : EnxLimit.Grid (ref P v n-θ+(ξ-bit p*(bit j-(Z-a)))) (p+j) := by
    rcases cases with ⟨Hj, -, gξ, -⟩ | ⟨Hj, xd, -⟩
    · exact gAdd (gUp Rg Hj) gξ
    · rw [← xd, sub_self, add_zero, Hj]; exact Rg
  refine ⟨Z, a, ρ, bit p*(bit j-(Z-a)), f, p, q, j, source, target, order, ga, rise, ρlt,
    gZf, aZ, lim, gZ, small, top, rfl, aligned, stage, ?_⟩
  rcases cases with ⟨Hj, nn, gξ, inf', walk⟩ | c2
  · left
    obtain ⟨-, -, -, ξθ, room⟩ := proper
    have dpos : 0 < bit p*(bit j-(Z-a)) := mul_pos (bit_pos p) (by linarith)
    have e1 : bit p*(bit j-(Z-a)) = bit (p+j) - bit p*(Z-a) := by
      rw [PullBack.bit_add]; ring
    have e2 : bit (p+f) = bit p * bit f := PullBack.bit_add p f
    have bk : bit k ≤ bit (p+f) := bit_le pf
    have m : bit p * bit f ≤ bit p * (Z-a) := mul_le_mul_of_nonneg_left gap (bit_pos p).le
    refine ⟨by omega, ⟨Hj, gξ, nn, by linarith, by linarith⟩, inf', walk⟩
  · exact .inr c2

/-- The leaf plugs into its consumer: `Integration.MakeCut` from the two hypotheses. -/
theorem makeCut_proved (first : FirstCells) (cut : CaseCut) : Integration.MakeCut :=
  L_cutpull.makeCut_proved (cutCells_proved first cut)

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_cutcells

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_cutcells.limit_by_adjacency
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_cutcells.cutCells_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_cutcells.makeCut_proved
