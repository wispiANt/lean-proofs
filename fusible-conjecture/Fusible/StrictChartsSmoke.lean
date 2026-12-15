module

public import Fusible.StrictCharts

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.StrictChartsSmoke
open GapA2 Cell EnxLimit Freeze StrictCharts
open Theorem6 (bit)

theorem round_trip {q r : ℚ} (e : StrictRankEdge r q) :
    InteriorPrefix q 1 r ∧ T q = r := ⟨edge_prefix e, edge_T e⟩

theorem consumer {x z : ℚ} {k d : ℕ} (g : LeastGrid x k) (w : InteriorPrefix x d z) :
    CellTrace 1 x d z ∧ CellTrace 2 x d z ∧ d ≤ k ∧ LeastGrid z (k-d) ∧
      CellTrace 1 (x - bit k) d (z - bit (k-d)) :=
  ⟨w.to_trace, trace_two w, (w.grid g).1, (w.grid g).2, (shift w g).lower (by norm_num)⟩

theorem at_two {a : ℚ} {p i : ℕ} (w : StrictLag 2 p a i) :
    p = 0 ∧ a = 1 ∧ i = 0 := lag_unique w lag_two

end FusibleNumber.TheoremC.HeightBridge.EB.StrictChartsSmoke

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictChartsSmoke.round_trip
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictChartsSmoke.consumer
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictChartsSmoke.at_two
