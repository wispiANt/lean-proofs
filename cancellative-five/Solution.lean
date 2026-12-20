module

public import Eventual

@[expose] public section

/-! Solutions of the four Challenge targets, restated verbatim over the
definitions in Foundation, which mirror Challenge. Challenge is not imported. -/
open Filter
namespace CancellativeFive

theorem sharp (n : ℕ) : 3125 * ex₅ n ≤ n ^ 5 := sharp_proof n

theorem multiples (n : ℕ) (h : 5 ∣ n) : ex₅ n = P n := multiples_proof n h

theorem eventual : ∃ N : ℕ, ∀ n ≥ N, ex₅ n = P n := eventual_proof

theorem density : Tendsto (fun n : ℕ => (ex₅ n : ℝ) / (n.choose 5 : ℝ))
    atTop (nhds (120 / 3125 : ℝ)) := density_proof

end CancellativeFive
