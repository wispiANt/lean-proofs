module

public import EvenHulls.CutsWidth
public import EvenHulls.CloneLower

@[expose] public section
noncomputable section
namespace EvenHulls.Fan
open MeasureTheory

theorem path_width_upper {m n : ℕ} (hm : 4 ≤ m) {x : ℕ → Point} (hn : 0 < n)
    (hc : x n = x 0) {K : Set Point} (hK : convexHull ℝ (x '' Set.Iio n) = K) :
    ∑ i ∈ Finset.range m, volume.real ((fun y => det (pathEdge m i) y) '' K) ≤
      ∑ j ∈ Finset.range n, gridSupport m (x (j+1) - x j) := by
  apply det_width_upper hn hc hK
  intro z
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [pathEdge_det hm, ← Finset.mul_sum, gridSupport]
  ring

end EvenHulls.Fan

