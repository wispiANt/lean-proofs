module

public import Mathlib.Tactic
public import Joined.RoundingRelativeError

@[expose] public section

open Finset Filter
open scoped Topology

namespace WindowRanks

/-- Comparing the two fields at the larger stop incurs only the two
stop errors and the field increment along each path. -/
theorem rounding_stop_common_rank (T U : ℤ) (F G : ℤ → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hF : |(T : ℝ)-F T| ≤ η) (hG : |(U : ℝ)-G U| ≤ η)
    (hMoveF : |F T-F (max T U)| ≤ η*(1+|((U-T : ℤ) : ℝ)|))
    (hMoveG : |G U-G (max T U)| ≤ η*(1+|((U-T : ℤ) : ℝ)|)) :
    |((U-T : ℤ) : ℝ)-(G (max T U)-F (max T U))| ≤
      4*η*(1+|((U-T : ℤ) : ℝ)|) := by
  have hEq : ((U-T : ℤ) : ℝ)-(G (max T U)-F (max T U)) =
      (((U : ℝ)-G U)+(G U-G (max T U)))+
      (-((T : ℝ)-F T)+(-(F T-F (max T U)))) := by push_cast; ring
  rw [hEq]
  have hA := abs_add_le ((U : ℝ)-G U) (G U-G (max T U))
  have hB := abs_add_le (-((T : ℝ)-F T)) (-(F T-F (max T U)))
  have hC := abs_add_le ((((U : ℝ)-G U)+(G U-G (max T U))))
    (-((T : ℝ)-F T)+(-(F T-F (max T U))))
  rw [abs_neg,abs_neg] at hB
  nlinarith only [hA,hB,hC,hF,hG,hMoveF,hMoveG,mul_nonneg hη (abs_nonneg (((U-T : ℤ) : ℝ)))]

open Classical in
/-- A uniform conditional comparison with a linear increment, together
with the two stopped field traversals, yields the relative approximation
to the integer cutoff change used in §24.4(4). -/
theorem rounding_stop_relative_limit {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    (w Z : (i : ℕ) → Ω i → ℝ)
    (T U : (i : ℕ) → Ω i → ℤ) (F G : (i : ℕ) → Ω i → ℤ → ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (hGood : ∀ η : ℝ, 0 < η → Tendsto (fun i =>
      ∑ x, if
        |(T i x : ℝ)-F i x (T i x)| ≤ η ∧
        |(U i x : ℝ)-G i x (U i x)| ≤ η ∧
        |F i x (T i x)-F i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|) ∧
        |G i x (U i x)-G i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|) ∧
        |G i x (max (T i x) (U i x))-F i x (max (T i x) (U i x))-Z i x| ≤ η
      then 0 else w i x) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i => ∑ x,
      if ε*(1+|((U i x-T i x : ℤ) : ℝ)|) < |((U i x-T i x : ℤ) : ℝ)-Z i x|
      then w i x else 0) atTop (𝓝 0) := by
  classical
  intro ε hε
  let η := ε/5
  have hη : 0 < η := by positivity
  specialize hGood η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGood
    (fun i => sum_nonneg fun x _ => by split_ifs <;> simp [hw i x]) ?_
  intro i
  apply sum_le_sum
  intro x _
  split_ifs with hFail hPass
  · obtain ⟨hTF,hUG,hMoveF,hMoveG,hLin⟩ := hPass
    have H := rounding_stop_common_rank (T i x) (U i x) (F i x) (G i x) η hη.le
      hTF hUG hMoveF hMoveG
    have hAbs := (abs_sub_le (((U i x-T i x : ℤ) : ℝ))
      (G i x (max (T i x) (U i x))-F i x (max (T i x) (U i x))) (Z i x)).trans
        (add_le_add H hLin)
    have hN : 0 ≤ η*|((U i x-T i x : ℤ) : ℝ)| := mul_nonneg hη.le (abs_nonneg _)
    dsimp only [η] at H hAbs hN
    nlinarith only [hFail,hAbs,hN]
  · exact le_rfl
  · exact le_rfl
  · exact hw i x

end WindowRanks
