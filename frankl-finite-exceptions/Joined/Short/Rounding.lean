module

public import Joined.Short.CutoffConclusion

@[expose] public section

/-! The deterministic part of Lemma 28.1: the gain bounds in its two cases give the rounding
of the coefficients to `0`, `±1` in mean square. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

/-- `y = c` inside and `y = -c` outside. -/
noncomputable def signedCoeff {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (x : Fin n) : ℝ :=
  if x.val < m then c x else -c x

/-- The bias `min (1 - δ) (2 y)` of the second case. -/
noncomputable def bias (δ y : ℝ) : ℝ := min (1 - δ) (2 * y)

theorem signedCoeff_sq {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (x : Fin n) :
    (signedCoeff m c x)^2 = (c x)^2 := by
  unfold signedCoeff; split_ifs <;> ring

theorem rounding_error {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (x : Fin n) :
    (c x - roundedCoeff m c x)^2 =
      (signedCoeff m c x - if 1 / 2 < signedCoeff m c x then 1 else 0)^2 := by
  unfold signedCoeff roundedCoeff
  rw [one_add_one_eq_two]
  by_cases h : x.val < m
  · simp only [h, if_true]
  · have e : (1 / 2 < -c x) ↔ (c x < -(1 / 2)) := by constructor <;> intro h <;> linarith
    simp only [h, if_false, e]
    split_ifs <;> ring

/-- Rounding error against the biased gain. -/
theorem biased_pointwise {δ y : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hy : y ≤ 1) :
    (y - if 1 / 2 < y then 1 else 0)^2 ≤ y * bias δ y - y^2 + 4 * δ * y^2 := by
  unfold bias
  split_ifs with h
  · rw [min_eq_left (by linarith)]
    nlinarith [mul_nonneg hδ₀ (show 0 ≤ y * (4 * y - 1) by nlinarith)]
  · rcases le_total (1 - δ) (2 * y) with h₁ | h₁
    · rw [min_eq_left h₁]
      nlinarith [mul_nonneg hδ₀ (show 0 ≤ y * (4 * y - 1) by nlinarith)]
    · rw [min_eq_right h₁]
      nlinarith [mul_nonneg hδ₀ (sq_nonneg y)]

/-- Rounding error against the distance to an integer. -/
theorem integer_pointwise {y : ℝ} (hy : y ≤ 1) (z : ℤ) :
    (y - if 1 / 2 < y then 1 else 0)^2 ≤ (y - z)^2 + if y ≤ -(1 / 2) then y^2 else 0 := by
  split_ifs with h h' h'
  · linarith
  · rcases le_or_gt 1 z with hz | hz
    · have : (1 : ℝ) ≤ z := by exact_mod_cast hz
      nlinarith
    · have : (z : ℝ) ≤ 0 := by exact_mod_cast (show z ≤ 0 by omega)
      nlinarith
  · nlinarith [sq_nonneg (y - z)]
  · push Not at h h'
    rcases le_or_gt 1 z with hz | hz
    · have : (1 : ℝ) ≤ z := by exact_mod_cast hz
      nlinarith
    · rcases le_or_gt z (-1) with hz' | hz'
      · have : (z : ℝ) ≤ -1 := by exact_mod_cast hz'
        nlinarith
      · obtain rfl : z = 0 := by omega
        simp

/-- The bound for the first case, `α S² → 0`: coefficients close to integers, no
moderately negative coefficients. -/
theorem rounding_of_integer {n : ℕ} (y : Fin n → ℝ) (z : Fin n → ℤ) (hy : ∀ x, y x ≤ 1)
    {R e₁ e₂ e₃ : ℝ} (h₁ : ∑ x, (y x - z x)^2 ≤ e₁)
    (h₂ : ∑ x ∈ univ.filter (fun x => -R ≤ y x ∧ y x ≤ -(1 / 2)), (y x)^2 ≤ e₂)
    (h₃ : ∑ x ∈ univ.filter (fun x => R < |y x|), (y x)^2 ≤ e₃) :
    ∑ x, (y x - if 1 / 2 < y x then 1 else 0)^2 ≤ e₁ + e₂ + e₃ := by
  rw [sum_filter] at h₂ h₃
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => (integer_pointwise (hy x) (z x)).trans ?_
  have := sq_nonneg (y x)
  by_cases h : y x ≤ -(1 / 2)
  · by_cases h' : -R ≤ y x
    · rw [if_pos h, if_pos ⟨h', h⟩]
      split_ifs <;> linarith
    · have : R < |y x| := lt_of_lt_of_le (by linarith) (neg_le_abs _)
      rw [if_pos h, if_pos this, if_neg fun hh => h' hh.1]
      linarith
  · rw [if_neg h, if_neg fun hh => h hh.2]
    split_ifs <;> linarith

/-- The bound for the second case, `α S² ≥ c`. -/
theorem rounding_of_bias {n : ℕ} (y : Fin n → ℝ) (hy : ∀ x, y x ≤ 1)
    {δ R e₁ e₂ V : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hR : 1 ≤ R)
    (h₁ : ∑ x ∈ univ.filter (fun x => |y x| ≤ R), y x * bias δ (y x) ≤ ∑ x, (y x)^2 + e₁)
    (h₂ : ∑ x ∈ univ.filter (fun x => R < |y x|), (y x)^2 ≤ e₂)
    (hV : ∑ x, (y x)^2 ≤ V) :
    ∑ x, (y x - if 1 / 2 < y x then 1 else 0)^2 ≤ e₁ + 2 * e₂ + 4 * δ * V := by
  have key : ∑ x, (y x - if 1 / 2 < y x then 1 else 0)^2 ≤
      ∑ x ∈ univ.filter (fun x => |y x| ≤ R), y x * bias δ (y x) - ∑ x, (y x)^2 +
        2 * ∑ x ∈ univ.filter (fun x => R < |y x|), (y x)^2 + 4 * δ * ∑ x, (y x)^2 := by
    rw [sum_filter, sum_filter, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases h : |y x| ≤ R
    · rw [if_pos h, if_neg (not_lt.mpr h)]
      have := biased_pointwise hδ₀ hδ (hy x)
      linarith
    · have hlt := not_le.mp h
      have : ¬ 1 / 2 < y x := by
        intro h'
        rw [abs_of_pos (by linarith)] at hlt
        linarith [hy x]
      rw [if_neg h, if_pos hlt, if_neg this]
      nlinarith [mul_nonneg hδ₀ (sq_nonneg (y x))]
  have := mul_le_mul_of_nonneg_left hV (show 0 ≤ 4 * δ by linarith)
  linarith

variable {s : Sequence} {K : ℕ → ℕ} {S : ℕ → ℝ} {c : (i : ℕ) → Fin (s.params i).n → ℝ}

/-- The large-coefficient estimate at the start of §28. -/
def LargeCoefficients (s : Sequence) (S : ℕ → ℝ) (c : (i : ℕ) → Fin (s.params i).n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ i in atTop,
    ∑ x ∈ univ.filter (fun x => A * S i < |c i x|), (c i x)^2 ≤
      ε * (s.params i).r * (S i)^2

/-- The outcome of the weighted designation in the first case. -/
def NoNegative (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ)
    (c : (i : ℕ) → Fin (s.params i).n → ℝ) (F : Filter ℕ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F,
    let y := signedCoeff (Split.pure (s.params i) (K i)).m (c i)
    ∑ x ∈ univ.filter (fun x => -(A * S i) ≤ y x ∧ y x ≤ -(1 / 2)), (y x)^2 ≤
      ε * (s.params i).r * (S i)^2

/-- The outcome of the weighted designation in the second case. -/
def BiasedGain (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ)
    (c : (i : ℕ) → Fin (s.params i).n → ℝ) (F : Filter ℕ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F,
    let y := signedCoeff (Split.pure (s.params i) (K i)).m (c i)
    ∑ x ∈ univ.filter (fun x => |y x| ≤ A * S i), y x * bias δ (y x) ≤
      ∑ x, (y x)^2 + ε * (s.params i).r * (S i)^2

theorem signed_abs {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (x : Fin n) :
    |signedCoeff m c x| = |c x| := by
  unfold signedCoeff; split_ifs <;> simp

/-- **Lemma 28.1**, first case, from its gain bound and 24.5. -/
theorem rounded_first {F : Filter ℕ} (hF : F ≤ atTop)
    (hy : ∀ᶠ i in F, ∀ x, signedCoeff (Split.pure (s.params i) (K i)).m (c i) x ≤ 1)
    (hL : LargeCoefficients s S c)
    (hZ : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F,
      ∑ x, (c i x - round (c i x))^2 ≤ ε * (s.params i).r * (S i)^2)
    (hN : NoNegative s K S c F) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F,
      ∑ x, (c i x - roundedCoeff (Split.pure (s.params i) (K i)).m (c i) x)^2 ≤
        ε * (s.params i).r * (S i)^2 := by
  intro ε hε
  obtain ⟨A, hA, hL⟩ := hL (ε / 3) (by positivity)
  filter_upwards [hy, hF hL, hZ (ε / 3) (by positivity), hN A hA (ε / 3) (by positivity)]
    with i hy hL hZ hN
  let m := (Split.pure (s.params i) (K i)).m
  simp only [rounding_error]
  refine (rounding_of_integer (signedCoeff m (c i))
    (fun x => if x.val < m then round (c i x) else -round (c i x)) hy
    (R := A * S i) (e₁ := ε / 3 * (s.params i).r * (S i)^2) ?_ hN
    (e₃ := ε / 3 * (s.params i).r * (S i)^2) ?_).trans (le_of_eq (by ring))
  · refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) hZ
    unfold signedCoeff
    split_ifs <;> push_cast <;> ring
  · simpa only [signed_abs, signedCoeff_sq] using hL

/-- **Lemma 28.1**, second case, from its gain bound. -/
theorem rounded_second {F : Filter ℕ} (hF : F ≤ atTop) (hS : ∀ i, 1 ≤ S i)
    (hy : ∀ᶠ i in F, ∀ x, signedCoeff (Split.pure (s.params i) (K i)).m (c i) x ≤ 1)
    (hsq : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∑ x, (c i x)^2 ≤ C * (s.params i).r * (S i)^2)
    (hL : LargeCoefficients s S c) (hB : BiasedGain s K S c F) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F,
      ∑ x, (c i x - roundedCoeff (Split.pure (s.params i) (K i)).m (c i) x)^2 ≤
        ε * (s.params i).r * (S i)^2 := by
  intro ε hε
  obtain ⟨C, hC, hsq⟩ := hsq
  obtain ⟨A, hA, hL⟩ := hL (ε / 8) (by positivity)
  let δ := min (1 / 2) (ε / (16 * C))
  have hδ : 0 < δ := by positivity
  have hδC : 4 * δ * C ≤ ε / 4 := by
    have := min_le_right (1 / 2 : ℝ) (ε / (16 * C))
    rw [le_div_iff₀ (by positivity)] at this
    dsimp only [δ]; linarith
  filter_upwards [hy, hF hsq, hF hL, hB A hA δ hδ (min_le_left _ _) (ε / 4) (by positivity)]
    with i hy hsq hL hB
  let m := (Split.pure (s.params i) (K i)).m
  simp only [rounding_error]
  refine (rounding_of_bias (signedCoeff m (c i)) hy hδ.le (min_le_left _ _)
    (R := A * S i) (by nlinarith [hS i]) hB (e₂ := ε / 8 * (s.params i).r * (S i)^2) ?_
    (V := C * (s.params i).r * (S i)^2) ?_).trans ?_
  · simpa only [signed_abs, signedCoeff_sq] using hL
  · simpa only [signedCoeff_sq] using hsq
  · have h : 0 ≤ ((s.params i).r : ℝ) * (S i)^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hδC h]

end WindowShort
