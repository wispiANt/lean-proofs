module

public import Joined.HiddenFieldCoordinates

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Centering a hidden test shifts every nonempty conditional
field by the same constant. Its rectangle increments are unchanged. -/
theorem hidden_field_centered_value {a : Parameters} (b : Split a)
    (F : HiddenField a) (X : Row a.n) (hX : (F.conditionalRows b X).Nonempty) :
    ({F with test := fun Y => F.test Y-F.center, center := 0} : HiddenField a).value b X =
      F.value b X-F.center := by
  unfold HiddenField.value
  have h (G : Row a.n → ℝ) : expectation (F.conditionalRows b X) G =
      𝔼 Y ∈ F.conditionalRows b X, G Y := (expect_eq_sum_div_card _ _).symm
  have hRows : ({F with test := fun Y => F.test Y-F.center, center := 0} : HiddenField a).conditionalRows b X =
      F.conditionalRows b X := rfl
  rw [hRows]
  simp only [h,expect_sub_distrib,expect_const hX]

/-- Clamping an arbitrary center to the bounded test range decreases
the squared input deviation, and the centered test is bounded by two. -/
theorem hidden_field_center_clamp {a : Parameters} (b : Split a) (F : HiddenField a)
    (hF : ∀ X, |F.test X| ≤ 1) :
    let c := max (-1 : ℝ) (min 1 F.center)
    let G : HiddenField a := {F with center := c}
    (∀ X, |G.test X-G.center| ≤ 2) ∧ G.deviation b ≤ F.deviation b := by
  intro c G
  have hc : |c| ≤ 1 := abs_le.mpr
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  constructor
  · intro X
    exact (abs_sub _ _).trans ((add_le_add (hF X) hc).trans_eq (by norm_num))
  · unfold HiddenField.deviation
    apply Real.sqrt_le_sqrt
    unfold expectation
    rw [← expect_eq_sum_div_card,← expect_eq_sum_div_card]
    have hRows : G.rows b = F.rows b := rfl
    rw [hRows]
    apply expect_le_expect
    intro X _
    have hx := abs_le.mp (hF X)
    have hPt : |F.test X-c| ≤ |F.test X-F.center| := by
      by_cases h₁ : F.center ≤ -1
      · have hc' : c = -1 := by dsimp only [c]; exact max_eq_left ((min_le_right _ _).trans h₁)
        rw [hc',abs_of_nonneg (by linarith only [hx.1]),abs_of_nonneg (by linarith only [hx.1,h₁])]
        linarith
      by_cases h₂ : F.center ≤ 1
      · have hc' : c = F.center := by dsimp only [c]; rw [min_eq_right h₂,max_eq_right (le_of_not_ge h₁)]
        rw [hc']
      · have hc' : c = 1 := by dsimp only [c]; rw [min_eq_left (le_of_not_ge h₂),max_eq_right (by norm_num)]
        rw [hc',abs_of_nonpos (by linarith only [hx.2]),abs_of_nonpos (by linarith only [hx.2,h₂])]
        linarith
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hPt 2

end WindowRanks
