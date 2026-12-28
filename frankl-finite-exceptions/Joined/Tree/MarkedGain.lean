module

public import Joined.Tree.Inclusion

@[expose] public section

open Finset LastTools

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- The coordinate `y` is the centred inside score or the negative of the
centred outside score. `multiplicity` is the change in row slots per mark
after uniform completion, with the sign absorbed into `y`. -/
noncomputable def markedGain (M : Finset α) (w y : α → ℝ) (N : ℕ)
    (multiplicity rows : ℝ) : ℝ :=
  multiplicity / rows * ∑ x ∈ M, -y x * wincl M w N {x}

/-- The gain is zero when rounding gives no marked slots. -/
theorem zero_marked_gain (M : Finset α) (w y : α → ℝ) (multiplicity rows : ℝ) :
    markedGain M w y 0 multiplicity rows = 0 := by
  simp [markedGain, wincl, wmean]

/-- §25.4 and §35.2. Any bounds on the exact divided symmetric sums over the
adverse labels give finite bounds on the gain. In particular the extrema
give the best bounds of this form. The local part size is `g`. -/
theorem marked_gain (M : Finset α) (y a : α → ℝ) (k : ℕ)
    {reference : α} (href : reference ∈ M) (href_a : a reference = 0)
    (hcenter : ∑ x ∈ M, y x = 0)
    (ha : ∀ x ∈ M, 0 ≤ a x) (hsupport : ∀ x ∈ M, a x ≠ 0 → y x < 0)
    (σ g multiplicity rows lower upper : ℝ)
    (hσ : 0 ≤ σ) (hg : 0 ≤ g) (hm : 0 ≤ multiplicity) (hr : 0 ≤ rows) :
    let w := fun x => 1 + σ * g * a x
    (∀ x ∈ M, a x ≠ 0 →
      lower ≤ inclusionCoefficient M w k x reference ∧
      inclusionCoefficient M w k x reference ≤ upper) →
    let scale := multiplicity / rows * (σ * g) * ∑ x ∈ M, a x * |y x|
    lower * scale ≤ markedGain M w y (k + 1) multiplicity rows ∧
      markedGain M w y (k + 1) multiplicity rows ≤ upper * scale := by
  dsimp only
  let w := fun x => 1 + σ * g * a x
  intro hb
  change (∀ x ∈ M, a x ≠ 0 →
      lower ≤ inclusionCoefficient M w k x reference ∧
      inclusionCoefficient M w k x reference ≤ upper) at hb
  have hmul : 0 ≤ multiplicity / rows := div_nonneg hm hr
  have hσg : 0 ≤ σ * g := mul_nonneg hσ hg
  have hzero : ∑ x ∈ M, (-y x) * wincl M w (k + 1) {reference} = 0 := by
    rw [← sum_mul, sum_neg_distrib, hcenter, neg_zero, zero_mul]
  have hid : markedGain M w y (k + 1) multiplicity rows =
      multiplicity / rows * (σ * g) *
      ∑ x ∈ M, a x * |y x| * inclusionCoefficient M w k x reference := by
    unfold markedGain
    have hshift : (∑ x ∈ M, -y x * wincl M w (k + 1) {x}) =
        ∑ x ∈ M, -y x * (wincl M w (k + 1) {x} - wincl M w (k + 1) {reference}) := by
      calc
        _ = (∑ x ∈ M, -y x * wincl M w (k + 1) {x}) -
              (∑ x ∈ M, -y x * wincl M w (k + 1) {reference}) := by rw [hzero, sub_zero]
        _ = _ := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun x _ => (mul_sub _ _ _).symm
    rw [hshift, mul_assoc (multiplicity / rows) (σ * g)]
    apply congrArg (fun value : ℝ => multiplicity / rows * value)
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    by_cases hxr : x = reference
    · subst x
      simp [href_a]
    rw [inclusion_difference M w k hx href hxr]
    by_cases hax : a x = 0
    · simp [w, href_a, hax]
    rw [abs_of_neg (hsupport x hx hax)]
    simp only [w, href_a, mul_zero, add_zero]
    ring
  rw [hid]
  have hl : lower * (∑ x ∈ M, a x * |y x|) ≤
      ∑ x ∈ M, a x * |y x| * inclusionCoefficient M w k x reference := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    by_cases hax : a x = 0
    · simp [hax]
    rw [mul_comm lower]
    exact mul_le_mul_of_nonneg_left (hb x hx hax).1 (mul_nonneg (ha x hx) (abs_nonneg _))
  have hu : (∑ x ∈ M, a x * |y x| * inclusionCoefficient M w k x reference) ≤
      upper * ∑ x ∈ M, a x * |y x| := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    by_cases hax : a x = 0
    · simp [hax]
    rw [mul_comm upper]
    exact mul_le_mul_of_nonneg_left (hb x hx hax).2 (mul_nonneg (ha x hx) (abs_nonneg _))
  constructor
  · rw [mul_left_comm lower]
    exact mul_le_mul_of_nonneg_left hl (mul_nonneg hmul hσg)
  · rw [mul_left_comm upper]
    exact mul_le_mul_of_nonneg_left hu (mul_nonneg hmul hσg)

omit [DecidableEq α] in
/-- Centring guarantees an unweighted reference in a nonempty part. -/
theorem exists_weightOne_reference (M : Finset α) (y a : α → ℝ)
    (hne : M.Nonempty) (hcenter : ∑ x ∈ M, y x = 0)
    (hsupport : ∀ x ∈ M, a x ≠ 0 → y x < 0) :
    ∃ x ∈ M, a x = 0 := by
  by_contra h
  push Not at h
  have hnegative := sum_neg (fun x hx => hsupport x hx (h x hx)) hne
  linarith

/-- Relative finite gain bound from the inclusion estimate. This is uniform
in the local part size `g` and uses the actual integer number of marks. -/
theorem markedGain_relative (M : Finset α) (y a : α → ℝ) (k : ℕ)
    (hne : M.Nonempty) (hcenter : ∑ x ∈ M, y x = 0)
    (ha : ∀ x ∈ M, 0 ≤ a x) (hsupport : ∀ x ∈ M, a x ≠ 0 → y x < 0)
    (σ g multiplicity rows B : ℝ)
    (hσ : 0 ≤ σ) (hg : 0 ≤ g) (hm : 0 ≤ multiplicity) (hr : 0 ≤ rows)
    (hk : k + 1 ≤ M.card)
    (hB : ∀ x ∈ M, 1 + σ * g * a x ≤ B)
    (he : ((k : ℝ) + 1) * B / (∑ x ∈ M, (1 + σ * g * a x)) ≤ 1 / 4) :
    let w := fun x => 1 + σ * g * a x
    let S := ∑ x ∈ M, w x
    let e := ((k : ℝ) + 1) * B / S
    let gain := ((k : ℝ) + 1) / S *
      (multiplicity / rows * (σ * g) * ∑ x ∈ M, a x * |y x|)
    (1 - 3 * e) * gain ≤ markedGain M w y (k + 1) multiplicity rows ∧
      markedGain M w y (k + 1) multiplicity rows ≤ (1 + 2 * e) * gain := by
  let w := fun x => 1 + σ * g * a x
  let S := ∑ x ∈ M, w x
  let e := ((k : ℝ) + 1) * B / S
  obtain ⟨z, hz, hz0⟩ := exists_weightOne_reference M y a hne hcenter hsupport
  have hw (x : α) (hx : x ∈ M) : 0 < w x := by
    have := ha x hx
    dsimp [w]
    positivity
  have hbound (x : α) (hx : x ∈ M) (hax : a x ≠ 0) :=
    inclusionCoefficient_bounds M w k B hw hB hk hx hz
      (fun h => hax (h ▸ hz0)) he
  let scale := multiplicity / rows * (σ * g) * ∑ x ∈ M, a x * |y x|
  have hscale (d : ℝ) : (d * ((k : ℝ) + 1) / S) * scale =
      d * (((k : ℝ) + 1) / S * scale) := by ring
  have h := marked_gain M y a k hz hz0 hcenter ha hsupport σ g multiplicity rows
    ((1 - 3 * e) * ((k : ℝ) + 1) / S) ((1 + 2 * e) * ((k : ℝ) + 1) / S)
    hσ hg hm hr hbound
  change ((1 - 3 * e) * ((k : ℝ) + 1) / S) * scale ≤
      markedGain M w y (k + 1) multiplicity rows ∧
    markedGain M w y (k + 1) multiplicity rows ≤ ((1 + 2 * e) * ((k : ℝ) + 1) / S) * scale at h
  rw [hscale, hscale] at h
  exact h

omit [DecidableEq α] in
/-- The likelihood variance scale in §25.4 with the balance inequality
written in the equivalent form `η * g ≤ C`. -/
theorem markedVariance_bound (M : Finset α) (a : α → ℝ) (η σ g C rows : ℝ)
    (hη : 0 ≤ η) (hg : 0 ≤ g) (hbalance : η * g ≤ C) (hr : 0 ≤ rows) :
    η^2 * (∑ x ∈ M, (1 + σ * g * a x - 1)^2) / rows ≤
      C^2 * σ^2 * (∑ x ∈ M, (a x)^2) / rows := by
  apply div_le_div_of_nonneg_right _ hr
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hsquare : (η * g)^2 ≤ C^2 := by
    have hn := mul_nonneg hη hg
    nlinarith [mul_nonneg (sub_nonneg.mpr hbalance) (show 0 ≤ C + η * g by linarith)]
  calc
    _ = (η * g)^2 * (σ^2 * (a x)^2) := by ring
    _ ≤ C^2 * (σ^2 * (a x)^2) :=
      mul_le_mul_of_nonneg_right hsquare (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

end WindowTree
