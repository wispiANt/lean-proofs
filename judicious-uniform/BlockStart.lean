module

public import BlockProgram

@[expose] public section

/-! Pointwise bounds on the initial segment for the two transferred
indices. A later price can still contribute on the initial segment, so
the decreasing suffix bound is checked on the entire table. -/
open Set
namespace TwoColours.Cells
open Reduced

namespace Program
variable {n r limit : ℕ} {a : Program n} {C : Clock r} {R dh dy m : ℝ → ℝ}
    {u : Prices} {index : ℝ → Fin (n+1)} {E : ℝ}

/-- The pass in `positive` already bounds the first cell with every later
price, so nothing remains to compute. -/
def initialTest (_ : Program n) (limit : ℕ) : Bool := Nat.beq limit 1

theorem tiny_of_prefix (hL : 3 ≤ a.L) (lo : a.L ≤ r-1) (hi : r-1 ≤ a.H)
    (s : SmoothClock C dh dy m) (inc : MonotoneOn index (Ioo 0 E))
    (band : ∀ v ∈ Ioo (0:ℝ) 1, v < E → (a.bands (index v)).Covers C R dh m u v)
    (start : ∀ v ∈ Ioo 0 (a.x 0).val, v < E → (index v).val < limit)
    (pos : positive a.bands a.L a.H a.prec a.budget = true)
    (ok : a.initialTest limit = true) :
    ∀ j ∈ Icc (1:ℕ) 2, ∀ p ∈ Ioo (0:ℝ) 1, p < E →
      ∀ v ∈ Ioo 0 (a.x 0).val, v < p →
      singleM C m j v + R p * singleW C j p * singleT C dh m j v ≤ (a.budget.A j).val := by
  intro j hj p hp he v hv hvp
  obtain ⟨hj1,hj2⟩ := hj
  have hlim : limit = 1 := Nat.eq_of_beq_eq_true ok
  have hJ := positive_J pos
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hvp.trans hp.2⟩
  have hvE := hvp.trans he
  have h0 : (index v).val = 0 := by have := start v hv hvE; omega
  exact (positive_fact pos (index v) hj1 (by omega)).pay (by simp [h0]) (band v hv' hvE).cell s hv'
    (by omega) lo hi (by omega) (inc ⟨hv.1,hvE⟩ ⟨hp.1,he⟩ hvp.le) (band p hp he) hp

end Program
end TwoColours.Cells
