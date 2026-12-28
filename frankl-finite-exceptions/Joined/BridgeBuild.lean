module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Joined.SplitQuantileSupport

@[expose] public section

/-! Recursive sampling over binary intervals (§3.2).
The recursion and deterministic support argument follow earlier work on this problem.
-/

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace Diffuse

def splitChildCount (l k : ℕ) (z : ℝ) : ℕ :=
  gaussianNatQuantile (splitCountLaw l k (l/2)) z

theorem splitChildCount_support {l k : ℕ} (hk : k ≤ l) (z : ℝ) :
    splitChildCount l k z ≤ l/2 ∧ splitChildCount l k z ≤ k ∧
      k - splitChildCount l k z ≤ l-l/2 := by
  apply splitQuantile_child_support (Nat.div_le_self l 2)
  exact (splitQuantile_eq_gaussianNatQuantile hk z).mpr rfl

/-- A Gaussian coordinate at each split supplies the left child count. -/
def bridgeBuild (l α k : ℕ) (w : ℕ → ℝ) : Finset ℕ :=
  if l ≤ 1 then (if k = 0 then ∅ else Ico α (α+l))
  else bridgeBuild (l/2) α (splitChildCount l k (w (α+l/2))) w ∪
    bridgeBuild (l-l/2) (α+l/2) (k-splitChildCount l k (w (α+l/2))) w
termination_by l
decreasing_by all_goals omega

theorem bridgeBuild_subset (l : ℕ) : ∀ (α k : ℕ) (w : ℕ → ℝ),
    bridgeBuild l α k w ⊆ Ico α (α+l) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k w
    rw [bridgeBuild]
    split_ifs with h₁ h₂
    · simp
    · exact subset_rfl
    · refine union_subset ((ih _ (by omega) _ _ _).trans ?_) ((ih _ (by omega) _ _ _).trans ?_)
      · exact Ico_subset_Ico le_rfl (by omega)
      · exact Ico_subset_Ico (by omega) (by omega)

theorem bridgeBuild_disjoint (l α k k' : ℕ) (w w' : ℕ → ℝ) :
    Disjoint (bridgeBuild (l/2) α k w) (bridgeBuild (l-l/2) (α+l/2) k' w') := by
  exact disjoint_of_subset_left (bridgeBuild_subset _ _ _ _)
    (disjoint_of_subset_right (bridgeBuild_subset _ _ _ _)
      (Ico_disjoint_Ico_consecutive _ _ _))

theorem bridgeBuild_card (l : ℕ) : ∀ (α k : ℕ) (w : ℕ → ℝ), k ≤ l →
    (bridgeBuild l α k w).card = k := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k w hk
    rw [bridgeBuild]
    split_ifs with h₁ h₂
    · rw [h₂]; rfl
    · rw [Nat.card_Ico]; omega
    · obtain ⟨hL,hP,hR⟩ := splitChildCount_support hk (w (α+l/2))
      rw [card_union_of_disjoint (bridgeBuild_disjoint _ _ _ _ _ _),
        ih _ (by omega) _ _ _ hL, ih _ (by omega) _ _ _ hR]
      omega

/-- The construction only consults split coordinates in the interior. -/
theorem bridgeBuild_congr (l : ℕ) : ∀ (α k : ℕ) (w w' : ℕ → ℝ),
    (∀ m, α < m → m < α+l → w m = w' m) → bridgeBuild l α k w = bridgeBuild l α k w' := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k w w' hw
    by_cases h₁ : l ≤ 1
    · rw [bridgeBuild, bridgeBuild.eq_1 l α k w', ite_eq_left h₁, ite_eq_left h₁]
    · rw [bridgeBuild, bridgeBuild.eq_1 l α k w', ite_eq_right h₁, ite_eq_right h₁,
        hw (α+l/2) (by omega) (by omega),
        ih _ (by omega) _ _ w w' fun m h₃ h₄ => hw m h₃ (by omega),
        ih _ (by omega) _ _ w w' fun m h₃ h₄ => hw m (by omega) (by omega)]

/-- The number of marked positions among the first `i`. -/
noncomputable def cnt (l α k i : ℕ) (w : ℕ → ℝ) : ℕ := ((bridgeBuild l α k w).filter fun x => x < α + i).card

lemma cnt_split {l α k i : ℕ} {w : ℕ → ℝ} (hl : 1 < l) (hk : k ≤ l) :
    cnt l α k i w = if i ≤ l / 2 then cnt (l / 2) α (splitChildCount l k (w (α + l / 2))) i w
      else splitChildCount l k (w (α + l / 2)) +
        cnt (l - l / 2) (α + l / 2) (k - splitChildCount l k (w (α + l / 2))) (i - l / 2) w := by
  obtain ⟨a1, a2, a3⟩ := splitChildCount_support hk (w (α + l / 2))
  have e : bridgeBuild l α k w = bridgeBuild (l / 2) α (splitChildCount l k (w (α + l / 2))) w ∪
      bridgeBuild (l - l / 2) (α + l / 2) (k - splitChildCount l k (w (α + l / 2))) w := by
    rw [bridgeBuild, ite_eq_right (by omega)]
  unfold cnt
  rw [e, filter_union, card_union_of_disjoint (disjoint_filter_filter (bridgeBuild_disjoint _ _ _ _ _ _))]
  have s1 := bridgeBuild_subset (l / 2) α (splitChildCount l k (w (α + l / 2))) w
  have s2 := bridgeBuild_subset (l - l / 2) (α + l / 2) (k - splitChildCount l k (w (α + l / 2))) w
  split_ifs with h
  · have : (bridgeBuild (l - l / 2) (α + l / 2) (k - splitChildCount l k (w (α + l / 2))) w).filter
        (fun x => x < α + i) = ∅ := filter_eq_empty_iff.2 fun x hx => by
      have := mem_Ico.1 (s2 hx); omega
    rw [this, card_empty, add_zero]
  · have : (bridgeBuild (l / 2) α (splitChildCount l k (w (α + l / 2))) w).filter (fun x => x < α + i) =
        bridgeBuild (l / 2) α (splitChildCount l k (w (α + l / 2))) w := filter_eq_self.2 fun x hx => by
      have := mem_Ico.1 (s1 hx); omega
    rw [this, bridgeBuild_card _ _ _ _ a1, show α + l / 2 + (i - l / 2) = α + i by omega]

lemma cnt_zero (l α k : ℕ) (w : ℕ → ℝ) : cnt l α k 0 w = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx; have := mem_Ico.1 (bridgeBuild_subset _ _ _ _ hx); omega

lemma cnt_full {l k : ℕ} (α : ℕ) (w : ℕ → ℝ) (hk : k ≤ l) : cnt l α k l w = k := by
  unfold cnt
  rw [filter_eq_self.2 fun x hx => (mem_Ico.1 (bridgeBuild_subset _ _ _ _ hx)).2, bridgeBuild_card _ _ _ _ hk]


end Diffuse
