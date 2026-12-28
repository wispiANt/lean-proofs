module

public import FixedProof.FinishStep
public import FixedProof.Scores.Round

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- Given the integrality, normalized-score comparison and wrong-sign
estimates, Lemma 46 supplies the slab for the vanishing-scale case. -/
theorem step_at_of_rounding {r n d m K L D : ℕ} {h δ₀ ε : ℝ}
    {F : Finset (Finset (Fin n))} {v v₀ : Fin n → ℝ}
    (hm : m ≤ n) (hv : MonoSides m v) (hcap : ∀ x, Sc.ysign m v₀ x ≤ 5 / 4)
    (hL : D * transition r m d K F δ₀ ≤ L)
    (hLH : (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ 1)
    (rounding :
      2 * ∑ x, (v x - round (v x)) ^ 2 + 10 * normSq (fun x => v x - v₀ x) +
          4 * ∑ x ∈ univ.filter (fun x => Sc.ysign m v₀ x < -(1 / 4)), Sc.ysign m v₀ x ^ 2 ≤
        ε / 4 * (transition r m d K F δ₀ : ℝ) ^ 2)
    (approx : normSq (fun x =>
      proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K) x - v₀ x) ≤
      ε / 4 * (transition r m d K F δ₀ : ℝ) ^ 2) :
    StepAt r n m d K h F δ₀ ε D := by
  obtain ⟨a, b, ha, hb, hbn, hs⟩ := Sc.lemma46 hm hv hcap
  have step_eq (x : Fin n) : Sc.step m a b x = slab m (m - a) (b - m) x := by
    unfold Sc.step slab
    split_ifs <;> first | (exfalso; omega) | norm_num
  simp only [step_eq] at hs
  exact step_at_of_slab_approx v₀ hL hLH (Nat.sub_le _ _) (by omega)
    approx (hs.trans rounding)

end Last
