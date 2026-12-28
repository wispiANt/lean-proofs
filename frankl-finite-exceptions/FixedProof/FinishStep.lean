module

public import FixedProof.Step.Defs
public import FixedProof.Last.Cut

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- The last two approximations in the deduction of Step. The cutoff
is taken at the short window required by Proposition 37. -/
theorem step_at_of_slab_approx {r n d m K L a b D : ℕ} {h δ₀ ε : ℝ}
    {F : Finset (Finset (Fin n))} (v : Fin n → ℝ)
    (hL : D * transition r m d K F δ₀ ≤ L)
    (hLH : (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ 1)
    (ha : a ≤ m) (hb : m + b ≤ n)
    (approx : normSq (fun x =>
      proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K) x - v x) ≤
      ε / 4 * (transition r m d K F δ₀ : ℝ) ^ 2)
    (hs : normSq (fun x => v x - slab m a b x) ≤
      ε / 4 * (transition r m d K F δ₀ : ℝ) ^ 2) :
    StepAt r n m d K h F δ₀ ε D := by
  refine ⟨L, a, b, hL, hLH, ha, hb, ?_⟩
  let p := proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K)
  have hsum : normSq (fun x => p x - slab m a b x) ≤
      2 * normSq (fun x => p x - v x) + 2 * normSq (fun x => v x - slab m a b x) := by
    unfold normSq
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    nlinarith only [sq_nonneg (p x - v x - (v x - slab m a b x))]
  exact hsum.trans (by linarith only [approx, hs])

/-- The nonvanishing-scale branch of Proposition 64 uses Lemma 34 once
the curved comparison bounds the cap-tilt score. -/
theorem step_at_of_cap_tilt {r n d m K L D : ℕ} {h δ₀ ε e C : ℝ}
    {F : Finset (Finset (Fin n))} (v : Fin n → ℝ)
    (hm : m ≤ n) (hv : MonoSides m v) (he : 0 < e) (he' : e ≤ 1 / 8)
    (hL : D * transition r m d K F δ₀ ≤ L)
    (hLH : (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ 1)
    (hCv : normSq v ≤ C * (transition r m d K F δ₀ : ℝ) ^ 2)
    (hcap : ∀ x : Fin n, (if x.val < m then v x else -v x) ≤ 1 + e)
    (hbudget : e * (1 + 4 * C) ≤ ε / 4)
    (hφ : ∑ x, cap m e v x * v x ≤
      normSq v + e * (transition r m d K F δ₀ : ℝ) ^ 2)
    (approx : normSq (fun x =>
      proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K) x - v x) ≤
      ε / 4 * (transition r m d K F δ₀ : ℝ) ^ 2) :
    StepAt r n m d K h F δ₀ ε D := by
  obtain ⟨a, b, ha, hb, hs⟩ := step_of_sum hm hv he he' hCv hcap hφ
  exact step_at_of_slab_approx v hL hLH ha hb approx
    (hs.trans (mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)))

end Last
