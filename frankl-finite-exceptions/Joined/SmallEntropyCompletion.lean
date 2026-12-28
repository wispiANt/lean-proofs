module

public import Joined.TargetComplementEntropy
public import Joined.TargetSelection

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

/-- Expose an avoiding row in the complement of the actual target union,
then choose a realization with both a low missing density and few losses.
The relative-entropy budget is charged on the union distribution. -/
theorem select_short_target_complement {Ω : Type*} {m n k l b c : ℕ}
    (S : Finset Ω) (w loss : Ω → ℝ) (targets : Ω → RowPair m n)
    (hMap : ∀ x ∈ S, targets x ∈ productSlice m n k l)
    (hW : IsFiniteLaw S w) (hLoss₀ : ∀ x ∈ S, 0 ≤ loss x)
    (hk : k+b ≤ m) (hl : l+c ≤ n)
    (D : Finset (RowPair m n)) (r τ budget : ℝ)
    (hr : 0 < r) (hτ : 0 < τ)
    (hLoss : ∑ x ∈ S, w x * loss x ≤ r / 10000)
    (hCost : cost (productSlice m n k l)
      (fun Z => ∑ x ∈ S.filter (fun x => targets x = Z), w x) ≤ budget)
    (hδ : density (productSlice m n b c) (· ∉ D) +
      2 * Real.sqrt (max ((b : ℝ) / (m-k : ℕ)) ((c : ℝ) / (n-l : ℕ)) * budget) ≤ τ) :
    ∃ x ∈ S, 0 < w x ∧ loss x ≤ r / 2000 ∧
      density ((productSlice m n b c).filter (PartDisjoint (targets x))) (· ∉ D) ≤ 5*τ := by
  classical
  let T := productSlice m n k l
  let p (Z : RowPair m n) := ∑ x ∈ S.filter (fun x => targets x = Z), w x
  let missing (Z : RowPair m n) := density ((productSlice m n b c).filter (PartDisjoint Z)) (· ∉ D)
  have hp : IsFiniteLaw T p :=
    ⟨fun Z _ => sum_nonneg fun x hx => hW.1 x (mem_filter.mp hx).1,
      (sum_fiberwise_of_maps_to (g := targets) hMap w).trans hW.2⟩
  have he : (∑ x ∈ S, w x * missing (targets x)) =
      ∑ Z ∈ T, p Z * missing Z := by
    rw [← sum_fiberwise_of_maps_to (g := targets) hMap]
    apply sum_congr rfl
    intro Z _
    unfold p
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  have hMissing := target_complement_missing_density hk hl p hp D
  have hsum : ∑ x ∈ S, w x * missing (targets x) ≤ τ := by
    rw [he]
    let factor : ℝ := max ((b : ℝ) / (m-k : ℕ)) ((c : ℝ) / (n-l : ℕ))
    have hfactor : 0 ≤ factor := by unfold factor; positivity
    have hc : factor * cost T p ≤ factor * budget := mul_le_mul_of_nonneg_left hCost hfactor
    have he := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (show (0 : ℝ) ≤ 2 by norm_num)
    exact hMissing.trans ((add_le_add_right he _).trans hδ)
  exact choose_short_targets S w loss (fun x => missing (targets x)) r τ hr hτ
    hW.1 hW.2 hLoss₀ (fun x _ => by unfold missing density; positivity) hLoss hsum

end WindowRanks
