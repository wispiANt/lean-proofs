module
public import Spectrum

@[expose] public section
namespace Spectrum

theorem no_interval : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ closure values :=
  noInterval (budget localBound) positive

theorem isolated_limit : ∃ x ∈ limits, ¬ AccPt x (Filter.principal limits) :=
  isolatedLimit (budget localBound) positive rich

end Spectrum
