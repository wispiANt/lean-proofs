module

import all Mathlib.Basic.Real.Basic
public import Chord.ClosingArithmetic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Chord.Closing
open RationalBounds

noncomputable def gammaScale (case : Case) (v : Fin 3 → ℝ) : ℝ :=
  if case.first then 1 else (parameters case).gap.eval v

noncomputable def eScale (case : Case) (v : Fin 3 → ℝ) : ℝ :=
  if case.first then (parameters case).gap.eval v else 1

def allowingBase (case : Case) : Bool := case.first || decide (case = .above)

private theorem scales_mul (case : Case) (v : Fin 3 → ℝ) :
    gammaScale case v * eScale case v = (parameters case).gap.eval v := by
  by_cases h : case.first = true <;> simp [gammaScale, eScale, h]

theorem compare_positive_difference {case : Case} {v : Fin 3 → ℝ}
    (check : (conclusion case).eval v)
    (γ X difference : ℝ)
    (hGap : 0 < (parameters case).gap.eval v)
    (hB : 0 < (parameters case).b.eval v)
    (hK : 0 ≤ (parameters case).k.eval v)
    (hR : 0 ≤ (parameters case).r.eval v)
    (hV : 0 < (parameters case).vh.eval v * (1 - (parameters case).vh.eval v))
    (hγ : (bounds case).gamma.eval v ≤ γ * gammaScale case v)
    (hDiff : difference ≤ (bounds case).difference.eval v)
    (hBase : allowingBase case = true →
      (bounds case).mLower.eval v + (parameters case).k.eval v / (parameters case).b.eval v ≤ X ∧
      0 ≤ X)
    (hE : 0 < (bounds case).eLower.eval v →
      (bounds case).eLower.eval v * (parameters case).gap.eval v /
        ((parameters case).vh.eval v * (1 - (parameters case).vh.eval v)) ≤ X) :
    0 < γ ∧ (0 < difference → difference < γ * X) := by
  let q := bounds case
  let p := parameters case
  let G := gammaScale case v
  let E := eScale case v
  let g := q.gamma.eval v
  let N := q.numerator.eval v
  let M := q.mLower.eval v
  let L := q.eLower.eval v
  let R := q.difference.eval v
  let w := p.b.eval v
  let k := p.k.eval v
  let V := p.vh.eval v * (1 - p.vh.eval v)
  let gap := p.gap.eval v
  have hG : 0 < G := by
    change 0 < if case.first then (1 : ℝ) else gap
    split
    · exact zero_lt_one
    · exact hGap
  have hES : 0 < E := by
    change 0 < if case.first then gap else (1 : ℝ)
    split
    · exact hGap
    · exact zero_lt_one
  have hN : 0 < N := check.1
  have hg : 0 < g := by
    have he : g = if case = .zero then N else N / (1 + p.r.eval v) := by
      cases case <;> rfl
    rw [he]
    split
    · exact hN
    · exact div_pos hN (by linarith only [hR])
  have hγPos : 0 < γ := pos_of_mul_pos_left (hg.trans_le hγ) hG.le
  refine ⟨hγPos, fun hdiff => ?_⟩
  have eCase (hL : 0 < L) (hc : 0 < g * L * E - R * V) : difference < γ * X := by
    have hX : L * gap ≤ X * V := (div_le_iff₀ hV).mp (hE hL)
    have hmul : g * L * E ≤ (γ * G) * L * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ hL.le) hES.le
    have heq : G * E = gap := scales_mul case v
    apply lt_of_mul_lt_mul_right _ hV.le
    calc
      _ ≤ R * V := mul_le_mul_of_nonneg_right hDiff hV.le
      _ < g * L * E := sub_pos.mp hc
      _ ≤ (γ * G) * L * E := hmul
      _ = γ * (L * gap) := by rw [← heq]; ring
      _ ≤ γ * (X * V) := mul_le_mul_of_nonneg_left hX hγPos.le
      _ = _ := by ring
  have baseCase (allow : allowingBase case = true)
      (hc : 0 < g * M - R * G ∨ 0 < (g * M - R * G) * w + g * k) :
      difference < γ * X := by
    obtain ⟨hX, hX0⟩ := hBase allow
    have hk0 : 0 ≤ k / w := div_nonneg hK hB.le
    have hM : R * G < g * (M + k / w) := by
      rcases hc with h | h
      · exact (sub_pos.mp h).trans_le
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hk0) hg.le)
      · apply lt_of_mul_lt_mul_right _ hB.le
        have heq : g * (M + k / w) * w = g * M * w + g * k := by
          rw [mul_add, add_mul, mul_assoc g (k / w) w, div_mul_cancel₀ _ hB.ne']
        rw [heq]
        linarith only [h]
    apply lt_of_mul_lt_mul_right _ hG.le
    calc
      _ ≤ R * G := mul_le_mul_of_nonneg_right hDiff hG.le
      _ < g * (M + k / w) := hM
      _ ≤ g * X := mul_le_mul_of_nonneg_left hX hg.le
      _ ≤ (γ * G) * X := mul_le_mul_of_nonneg_right hγ hX0
      _ = _ := by ring
  have eOrBase : R < 0 ∨ (0 < L ∧ 0 < g * L * E - R * V) ∨
      (allowingBase case = true ∧
        (0 < g * M - R * G ∨ 0 < (g * M - R * G) * w + g * k)) := by
    cases case with
    | one =>
      rcases check.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    | two =>
      rcases check.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    | above =>
      rcases check.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    | below =>
      rcases check.2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    | zero =>
      rcases check.2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rcases eOrBase with hn | ⟨hL, h⟩ | ⟨allow, h⟩
  · exact (not_lt_of_ge (hdiff.le.trans hDiff)) hn |>.elim
  · exact eCase hL h
  · exact baseCase allow h

/-- The complementary branch of (10), using the bound
`γ ≤ 1/(1−f)` when `X` is negative. -/
theorem compare_nonpositive_difference {γ X m₁ m₂ f : ℝ}
    (hγ : 0 ≤ γ) (hf : 0 < 1 - f) (hupper : γ ≤ 1 / (1 - f))
    (hm₁ : 0 ≤ m₁) (hd : m₂ ≤ m₁) (hX : (1-f)*m₂ ≤ X) :
    m₂ - m₁ ≤ γ * X := by
  by_cases hx : 0 ≤ X
  · exact (sub_nonpos.mpr hd).trans (mul_nonneg hγ hx)
  · calc
      _ ≤ m₂ := sub_le_self _ hm₁
      _ = (1 / (1 - f)) * ((1 - f) * m₂) := by
        rw [← mul_assoc, one_div, inv_mul_cancel₀ hf.ne', one_mul]
      _ ≤ (1 / (1 - f)) * X := mul_le_mul_of_nonneg_left hX (one_div_pos.mpr hf).le
      _ ≤ γ * X := mul_le_mul_of_nonpos_right hupper (le_of_not_ge hx)

end Chord.Closing
