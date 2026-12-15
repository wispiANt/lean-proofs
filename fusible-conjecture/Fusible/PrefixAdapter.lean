module

public import Fusible.Integration

@[expose] public section

/-!
# `PrefixAdapter`: the slot `Integration.PrefixStage`

"Stages". At lower
equality `R = R₀ = v+1-d` the reference is a pure cell over a base at least 2. `Stage2` turns this into `Big R₀` only. Integration asks for the
whole stage order `StageOrder (V-u) R₀`, at `u = b_(h(g))`.

Proof. Write `x = V-u`. On a `Tail` row `F = x+θ` and `F < r` (`Tail.F_lt_ref`), so
`x < r-θ = R₀`. Under IH every stage `b` of `x` has `b+1 ≤ x`
(R `orderedOmegaDerivative_first`), so `b ≤ R₀-1` and hence `b ≤ w`, the base of `R₀`
(`base_spec`). `R₀` is the pure cell `C(w,i)` (StageTransfer `bottom_reference_pure`),
which is the window bottom `edge w i`, and every base `b ≤ w` is a stage of it
(R `orderedOmegaDerivative_bottom`). No hypothesis beyond the `Tail` row is used; the
slot's `InfiniteLeftRank (V-u)` premise is not needed.

Nothing is restated: `PrefixStage`, `StageOrder`, `Tail`, `width` are Integration's and
PositiveCommon's.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.PrefixAdapter
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon
open Theorem6 (bit)
open StageTransfer

noncomputable section

/-- Every ordered stage of a point `x < R₀ = v+1-b_(h(v)+n+1)` below `P` is a stage of
`R₀`, under IH at `P` (extended from stage 3/2 to every stage). -/
theorem stage_below_bottom {P v x : ℚ} {n : ℕ} (ih : IH P) (fv : IsFusible v) (v2 : 2 < v)
    (xr : x < v + 1 - bit (hmax v + n + 1)) (xP : x < P) (b : OmegaBase)
    (st : OrderedOmegaDerivative b x) :
    OrderedOmegaDerivative b (v + 1 - bit (hmax v + n + 1)) := by
  have hp := bottom_reference_pure fv (by linarith) n
  have first := orderedOmegaDerivative_first b (fun t ft tx => ih t ft (tx.trans xP)) st
  have r1 : (1:ℚ) ≤ v + 1 - bit (hmax v + n + 1) := by linarith [b.2.2]
  obtain ⟨fw, -, wmax⟩ := base_spec r1
  have bw : b.val ≤ base (v + 1 - bit (hmax v + n + 1)) := wmax b.val b.2.1 (by linarith)
  have stage := orderedOmegaDerivative_bottom b (idx (v + 1 - bit (hmax v + n + 1))) fw bw
  have edge : Theorem6.edge (base (v + 1 - bit (hmax v + n + 1)))
      (idx (v + 1 - bit (hmax v + n + 1))) =
      cellR (base (v + 1 - bit (hmax v + n + 1))) (idx (v + 1 - bit (hmax v + n + 1))) := by
    unfold Theorem6.edge cellR Theorem6.S; ring
  rw [edge, ← hp.1] at stage
  exact stage

/-- The slot `Integration.PrefixStage`, as stated. -/
theorem prefixStage_proved : Integration.PrefixStage := by
  unfold Integration.PrefixStage
  intro C n K P v F g θ X V h bottom _inf
  unfold Integration.StageOrder
  intro b st
  have e : Integration.width v n = bit (hmax v + n + 1) := by
    rw [Integration.width_eq]; congr 1; omega
  have lt := h.F_lt_ref
  have rP := h.ref_lt
  have fv := h.FV
  have pos := h.pos
  have xr : V - bit (hmax g) < v + 1 - bit (hmax v + n + 1) := by
    rw [← e, ← bottom]; linarith
  have xP : V - bit (hmax g) < P := by linarith
  rw [bottom, e]
  exact stage_below_bottom h.failed.ih h.failed.row.iv.1 h.failed.row.band xr xP b st

end

#print axioms stage_below_bottom
#print axioms prefixStage_proved

end FusibleNumber.TheoremC.HeightBridge.EB.PrefixAdapter
