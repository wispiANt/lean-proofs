module

public import Joined.ContrastMixtureJets

@[expose] public section

open scoped NNReal

namespace Window.Pairs
noncomputable section

theorem compact_mixture_jets (lo hi d a κ : ℝ) (v : ℝ≥0)
    (hlo : 0 < lo) (hld : lo ≤ d) (hdh : d ≤ hi)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1/2) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1/4)
    (hv : d*(v : ℝ) ≤ 1/32) (n : ℕ) (t : ℝ) :
    let H := fun t => contrastWeight a d v t - κ * contrastWeight a (4*d) v t
    ‖iteratedFDeriv ℝ n H t‖ ≤
      3 * n.factorial * Real.exp (-(lo/5)*t^2) * (1+8*hi*(1+|t|))^n := by
  intro H
  have hd := hlo.trans_le hld
  refine (contrast_mixture_jet_bound a d κ v ha ha₁ hd hκ hκ₁ hv n t).trans ?_
  gcongr

end
end Window.Pairs
