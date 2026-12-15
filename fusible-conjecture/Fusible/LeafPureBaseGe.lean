-- `LeafPureBaseGe`: the VisitAStage hypothesis PureBaseGe (R starts its
-- pure walk on a base b ≥ Z).
module

public import Fusible.LeafVisitAStage
public import Fusible.StageTransfer

@[expose] public section

/-! "Let R start its pure walk on b at precision K, with b ≥ Z", where b ≥ Z holds
by the split X,V at P₀ or by the explicit bottom bound.

V and X are a legal split of the lowered parent P₀ = P − θ/2 (X + V = c + R = 2P₀ − 1).
* P₀ strict ("transfer the stage of V by fusion and strict descent"): the stage
  of V passes through the fusion and the strict window to the reference ref P₀ = R
  (`StageTransfer.stage_transfer_window`), and strict descent keeps the exact stage, which is the
  base b of R's first pure cell (`lag_stage`). So stage(V) ≤ b.
* P₀ a lower edge: R = R₀ = v+1−d is itself a pure cell C(c,i), so
  R's strict lag is 0 and b = c (`lag_unique`). V ≤ R₀ − d, and an ordered stage B of V has
  B+1 ≤ V (`orderedOmegaDerivative_first`), so B < R₀ − 1 < S c, hence B ≤ c by adjacency.

Only `Tail` (premises) and an ordered stage of V are used; the slot's other antecedents and
the exactness of the stage are not needed. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purebasege
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
noncomputable section
set_option maxHeartbeats 1600000

variable {C n K : ℕ} {P v F g θ X V : ℚ}

/-- Via: every ordered stage B of V is at most
the base b of the first pure cell reached by R = r − θ after its strict lag. -/
theorem pure_base_ge (h : Tail C P v F g n θ X V K) {b : ℚ} {q k : ℕ} {B : OmegaBase}
    (lr : StrictLag (ref P v n - θ) q b k) (st : OrderedOmegaDerivative B V) : B.val ≤ b := by
  have row := h.failed.row
  have ih := h.failed.ih
  have sum : V + X = 2*P - 1 - θ := by linarith only [h.sum, h.FV, h.gX]
  have lo : Theorem6.edge v n ≤ P - θ/2 := by
    change v + gapOf v + 1 - gapOf v / 2^n ≤ P - θ/2
    linarith only [h.base_le_R, ref_eq P v n]
  have hi : P - θ/2 < Theorem6.edge v (n+1) := by
    change P - θ/2 < v + gapOf v + 1 - gapOf v / 2^(n+1)
    linarith only [(PositiveCommon.window_bounds row).2, h.pos]
  have ref0 : ref (P - θ/2) v n = ref P v n - θ := by
    rw [ref_eq, ref_eq P v n]
    ring
  have RP : ref P v n - θ < P := by linarith [h.ref_lt, h.pos]
  let A : OmegaBase := ⟨b, lr.1, lr.2.1⟩
  have exR : ExactOrderedOmegaDerivative A (ref P v n - θ) := (lag_stage lr ih RP.le A).mpr rfl
  rcases lo.eq_or_lt with atEdge | strict
  · -- Lower edge: R = R₀ = v+1−d is a pure cell, so R's strict lag is zero.
    have e2 : v + gapOf v + 1 - gapOf v / 2^n = P - θ/2 := atEdge
    have tick : gapOf v / 2^n = bit (hmax v + n + 1) := by
      unfold gapOf bit
      rw [div_div, ← pow_add, show hmax v + 1 + n = hmax v + n + 1 by omega]
    have dpos : 0 < gapOf v / 2^n := div_pos (gapOf_pos v) (by positivity)
    have hR : ref P v n - θ = v + 1 - bit (hmax v + n + 1) := by
      rw [← tick]
      linarith only [ref_eq P v n, e2]
    have hZ : Z v = v + 2 * gapOf v := rfl
    have VR : V < ref P v n - θ := by linarith only [sum, h.XL, hZ, e2, ref_eq P v n, dpos]
    have v2 : 2 < v := row.band
    obtain ⟨cell, -, -⟩ := StageTransfer.bottom_reference_pure row.iv.1 (by linarith) n
    set r := v + 1 - bit (hmax v + n + 1) with hr
    have bl := Theorem6.bit_le (Nat.zero_le (hmax v + n + 1))
    have b0 : bit 0 = (1:ℚ) := by norm_num [bit]
    have fb : IsFusible (base r) := (base_spec (by linarith : (1:ℚ) ≤ r)).1
    have b2 := StageTransfer.bottom_reference_base_ge_two row.iv.1 v2 n
    obtain ⟨c, i, fc, c2, rc⟩ : ∃ c i, IsFusible c ∧ 2 ≤ c ∧ ref P v n - θ = cellR c i :=
      ⟨base r, idx r, fb, b2, hR.trans cell⟩
    have lagC : StrictLag (ref P v n - θ) 0 c i := by
      rw [rc]
      exact lag_zero fc (by linarith) i
    obtain ⟨-, bc, -⟩ := lag_unique lr lagC
    have first := orderedOmegaDerivative_first B (fun y fy lt => ih y fy (lt.trans (VR.trans RP))) st
    have top := Leaf_visitastage.cell_lt c i
    rw [← rc] at top
    rw [bc]
    by_contra! gt
    exact (succ_eq fc).2 B.val B.2.1 ⟨gt, by unfold gapOf at top; linarith⟩
  · -- Strict P₀: the stage of V transfers through the split V, X to ref P₀ = R.
    have sp : Split (P - θ/2) V X := by
      refine ⟨(st.infinite 0).fusible, h.fX, ?_, by linarith only [sum]⟩
      rw [abs_lt]
      constructor <;> linarith only [sum, h.XL, h.VL, bit_pos (hmax g), parent_lt row, h.pos]
    have tr := StageTransfer.stage_transfer_window (m := 0) ih row.iv.1 strict hi
      (by linarith only [h.pos]) st h.fX sp
    rw [ref0] at tr
    by_contra! lt
    exact exR.2 (tr.mono (le_of_not_gt fun bad => (succ_eq lr.1).2 _ B.2.1 ⟨lt, bad⟩))

/-- The VisitAStage hypothesis `PureBaseGe`, as stated in
`LeafVisitAStage`. -/
theorem PureBaseGe_proved : Leaf_visitastage.PureBaseGe := by
  intro C n K l D P v F g θ X V _ h _ _ _ _ b q k B lr ex _
  exact pure_base_ge h lr ex.1

/-- Wiring: the BoundVisit leaf VisitAStage with PureBaseGe discharged. -/
theorem VisitAStage_full : L_boundvisit.VisitAStage :=
  Leaf_visitastage.VisitAStage_proved PureBaseGe_proved

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purebasege

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purebasege.pure_base_ge
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purebasege.PureBaseGe_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_purebasege.VisitAStage_full
