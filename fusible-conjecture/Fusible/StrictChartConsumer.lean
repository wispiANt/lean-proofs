module

public import Fusible.StrictChartsSmoke
public import Fusible.StrictChartAdapters

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.StrictChartConsumer
open GapA2 Cell EnxLimit Freeze StrictCharts PositiveCommon
open Theorem6 (bit)

theorem at_cut {x : ℚ} (ih : IH x) (inf : InfiniteLeftRank x) :
    ∃ p a i, StrictLag x p a i ∧ PriceLaws.Descends p (cellR a i) x := by
  obtain ⟨p, a, i, lag⟩ := lag_exists ih le_rfl inf
  exact ⟨p, a, i, lag, descends_iff.mpr lag.2.2⟩

/-- Integration test with the two independent inputs to the reduction.
Neither descent nor finite-end classification is a caller assumption. -/
theorem positive {C n K : ℕ} {P v F g θ X V : ℚ} (h : Tail C P v F g n θ X V K)
    (adj : AdjacentCellTest (F - bit (K+1)) K)
    (transfer : InfiniteLeftRank V → InfiniteLeftRank (ref P v n - θ)) :
    ∃ (dF : Descent F K) (dr : Descent (ref P v n) K),
      InteriorPrefix F dF.p dF.e ∧ InteriorPrefix (ref P v n) dr.p dr.e ∧
      Common P v F g n θ X V K dF dr := by
  obtain ⟨dF, dr, wf, wr, _⟩ := paired h
  have fin := finite_end h dF wf (h.upper_infinite adj)
  exact ⟨dF, dr, wf, wr, common h dF dr ⟨adj, transfer, fin⟩⟩

end FusibleNumber.TheoremC.HeightBridge.EB.StrictChartConsumer

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictChartConsumer.at_cut
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictChartConsumer.positive
