module

public import Fusible.PositiveCommon
public import Fusible.StageTransfer
public import Fusible.FiniteRoofCells
public import Fusible.MinimalFailure
public import Fusible.StrictChartConsumer

@[expose] public section

/-! The two local inputs and their composition with the strict descents. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.PositiveImports
open GapA2 Cell EnxLimit Freeze PositiveCommon
open Theorem6 (bit bit_pos bit_succ)

variable {C n K : ℕ} {P v F g θ X V : ℚ}

/-- At the lowered parent, put the stage on V and the ordinary rank on X.
At full offset the reference is the bottom head, even for n = 0. -/
theorem transfer (h : Tail C P v F g n θ X V K) :
    InfiniteLeftRank V → InfiniteLeftRank (ref P v n - θ) := by
  intro inf
  have row := h.failed.row
  have sum : V + X = 2*P - 1 - θ := by linarith only [h.sum, h.FV, h.gX]
  have sp : Split (P - θ/2) V X := by
    refine ⟨(inf 0).fusible, h.fX, ?_, by linarith only [sum]⟩
    rw [abs_lt]
    constructor <;> linarith only [sum, h.XL, h.VL, bit_pos (hmax g), parent_lt row, h.pos]
  have lo : Theorem6.edge v n ≤ P - θ/2 := by
    change v + gapOf v + 1 - gapOf v / 2^n ≤ P - θ/2
    linarith only [h.base_le_R, ref_eq P v n]
  have hi : P - θ/2 < Theorem6.edge v (n+1) := by
    change P - θ/2 < v + gapOf v + 1 - gapOf v / 2^(n+1)
    linarith only [(PositiveCommon.window_bounds row).2, h.pos]
  have ref0 : ref (P - θ/2) v n = ref P v n - θ := by
    rw [ref_eq, ref_eq P v n]
    ring
  rw [← ref0]
  rcases lo.eq_or_lt with edge | strict
  · rw [← edge, ref_eq]
    have tick : gapOf v / 2^n = bit (hmax v + n + 1) := by
      unfold gapOf bit
      rw [div_div, ← pow_add, show hmax v + 1 + n = hmax v + n + 1 by omega]
    unfold Theorem6.edge Theorem6.S
    rw [tick]
    convert StageTransfer.bottom_reference_infinite row.iv.1 row.band n using 1
    ring
  · have st := StageTransfer.stage_transfer_window (m := 0) h.failed.ih row.iv.1
      strict hi (by linarith only [h.pos]) ((orderedOmegaDerivative_one_iff V).mpr inf) h.fX sp
    exact st.infinite

/-- A finite roof charges one height unit at an occupied midpoint. The
odd numerator returned by the cell law must be 1 at depth K+1. -/
theorem midpoint_price {x : ℚ} (ih : IH P) (x2 : 2 ≤ x) (fx : IsFusible x)
    (gx : EnxLimit.Grid x K) (top : x + bit K ≤ P) (fm : IsFusible (x + bit (K+1))) :
    AdjacentCellTest x K := by
  intro _ finite
  obtain ⟨i, missing⟩ : ∃ i, ¬ HasLeftRank i (x + bit K) := not_forall.mp finite
  have lo := lt_add_of_pos_right x (bit_pos (K+1))
  have hi : x + bit (K+1) < x + bit K := by linarith [bit_succ K, bit_pos K]
  have kx := reflection_floor_hmax fx fm lo hi
  obtain ⟨m, a, km, odd, _, rep, _, price, _⟩ :=
    finite_roof_cell_operand ih x2 fx gx top
      (show hmax x = K + (hmax x - K) by omega) missing fm lo hi
  have deficit : bit (K+1) = (a:ℚ) / 2^m := by linarith only [rep, bit_succ K]
  have depth : m = K+1 := by
    have bound : m ≤ K+1 := le_of_not_gt fun lt =>
      reflection_earlier_grid_impossible odd deficit lt (grid_bit (K+1))
    omega
  rw [depth] at deficit price
  have one : (a:ℚ) = 1 := (div_left_inj' (by positivity : (2:ℚ)^(K+1) ≠ 0)).mp deficit.symm
  rw [show a = 1 by exact_mod_cast one, pc_one] at price
  omega

/-- Use the last truncation for the floor, even when θ = ε. The original
cutoff suffices because the roof is at most the reference. -/
theorem adjacent (h : Tail C P v F g n θ X V K) :
    AdjacentCellTest (F - bit (K+1)) K := by
  have gx := grid_drop h.Fgrid h.Fexact
  have roof : F - bit (K+1) + bit K = F + bit (K+1) := by linarith [bit_succ K]
  have top : F - bit (K+1) + bit K < P := by
    rw [roof]
    exact h.upper_occupied.2.trans_lt h.ref_lt
  have x2 := reflection_floor_at_least_two gx (StrictCharts.tail_lower h)
    (by rw [roof]; exact lt_add_of_pos_right _ (bit_pos _))
  exact midpoint_price h.failed.ih x2 h.last.1 gx top.le
    (by rw [sub_add_cancel]; exact h.failed.row.split.left)

/-- Preserve both caller-selected descents and the finite end of the first. -/
theorem common_reduced (h : Tail C P v F g n θ X V K)
    (dF : Descent F K) (dr : Descent (ref P v n) K) (fin : FiniteEnd dF) :
    Common P v F g n θ X V K dF dr :=
  PositiveCommon.common h dF dr ⟨adjacent h, transfer h, fin⟩

/-- Entry point for the positive tail. Both strict prefixes refer to the same records
as the two prices and the conditional finite classification in Common. -/
theorem positive (h : Tail C P v F g n θ X V K) :
    ∃ (dF : Descent F K) (dr : Descent (ref P v n) K),
      InteriorPrefix F dF.p dF.e ∧ InteriorPrefix (ref P v n) dr.p dr.e ∧
      Common P v F g n θ X V K dF dr :=
  StrictChartConsumer.positive h (adjacent h) (transfer h)

/-- Direct use of both inputs before choosing either descent. -/
theorem infinite_neighbors (h : Tail C P v F g n θ X V K) :
    InfiniteLeftRank (ref P v n - θ) ∧ InfiniteLeftRank (F + bit (K+1)) :=
  ⟨transfer h h.Vomega, h.upper_infinite (adjacent h)⟩

/-- Consumer check for (13) and the upper neighbor on fixed records. -/
theorem reduced_consumer (h : Tail C P v F g n θ X V K)
    (dF : Descent F K) (dr : Descent (ref P v n) K) (fin : FiniteEnd dF) :
    (hmax (F - bit (K+1)) ≤ hmax (ref P v n - bit (K+1)) ∧
     hmax (ref P v n - bit (K+1)) + 1 ≤ hmax (ref P v n) ∧
     hmax (ref P v n) + 1 ≤ hmax F) ∧ InfiniteLeftRank (F + bit (K+1)) := by
  have c := common_reduced h dF dr fin
  exact ⟨c.thirteen, c.upper.2.2⟩

/-- Caller check on the original minimizing pair, with the normalization
inputs explicit. No second choice of a pair is involved. -/
theorem positive_of_minimal (m : MinimalFailure.Minimal C P v F g n)
    (pos : 0 < θ) (small : θ < bit (hmax g))
    (θgrid : EnxLimit.Grid θ (K+1)) (θexact : ¬ EnxLimit.Grid θ K) (deep : hmax g ≤ K)
    (Fgrid : EnxLimit.Grid F (K+1)) (Fexact : ¬ EnxLimit.Grid F K)
    (rgrid : EnxLimit.Grid (ref P v n) (K+1)) (rexact : ¬ EnxLimit.Grid (ref P v n) K)
    (wide : hmax v + 1 + n + 4 ≤ hmax g)
    (fX : IsFusible X) (XL : Z v ≤ X) (gX : g = X + bit (hmax g))
    (Vomega : InfiniteLeftRank V) (Vgrid : EnxLimit.Grid V (hmax g))
    (FV : F = V - bit (hmax g) + θ) (VL : Z v ≤ V - bit (hmax g)) :
    ∃ (dF : Descent F K) (dr : Descent (ref P v n) K),
      InteriorPrefix F dF.p dF.e ∧ InteriorPrefix (ref P v n) dr.p dr.e ∧
      Common P v F g n θ X V K dF dr := by
  have h : Tail C P v F g n θ X V K :=
    ⟨m.failed, pos, small, θgrid, θexact, deep, Fgrid, Fexact, rgrid, rexact, wide,
      fX, XL, gX, Vomega, Vgrid, FV, VL⟩
  exact positive h

end FusibleNumber.TheoremC.HeightBridge.EB.PositiveImports

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveImports.transfer
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveImports.midpoint_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveImports.adjacent
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveImports.common_reduced
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveImports.positive
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveImports.infinite_neighbors
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveImports.reduced_consumer
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PositiveImports.positive_of_minimal
