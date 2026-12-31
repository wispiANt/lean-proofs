module
public import AsymmetricCovering

public section
namespace AsymmetricCovering

theorem asymmetric_covering_limit :
  ∀ R : ℕ, 1 ≤ R → Filter.Tendsto
    (fun n : ℕ => (n : ℝ)^R * (D n R : ℝ) / (2 : ℝ)^n)
    Filter.atTop (nhds ((2 : ℝ)^R * (R.factorial : ℝ))) := solution

end AsymmetricCovering
