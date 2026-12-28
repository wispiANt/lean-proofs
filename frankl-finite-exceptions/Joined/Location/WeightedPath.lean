module

public import Mathlib.Analysis.Asymptotics.Defs
public import Joined.Location.EndWeightMixture

@[expose] public section

namespace Location

open Finset Filter
open scoped Topology

/-- Per-operation errors retain division by the total weight. This
cancels the number of operations, even for a growing weight total. -/
theorem weighted_path_error {ι : Type*} (steps : Finset ι)
    (error rate : ι → ℝ) (r T b e : ℝ) (hT : 0 < T) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (he : 0 ≤ e)
    (hcount : (steps.card:ℝ) ≤ r*T)
    (hRate : ∀ j ∈ steps, 0 ≤ rate j ∧ r*rate j ≤ 1)
    (herr : ∀ j ∈ steps, |error j| ≤ e*rate j*b/T) :
    |∑ j ∈ steps, error j| ≤ e*b := by
  have hc := abs_sum_le_sum_abs error steps
  have hr₀ : 0 < r ∨ steps = ∅ := by
    by_cases h : 0 < r
    · exact Or.inl h
    · have h' : r = 0 := le_antisymm (le_of_not_gt h) hr
      rw [h',zero_mul] at hcount
      exact Or.inr (card_eq_zero.mp (by exact_mod_cast le_antisymm hcount (Nat.cast_nonneg _)))
  rcases hr₀ with hr' | rfl
  · calc
      _ ≤ ∑ j ∈ steps, |error j| := hc
      _ ≤ ∑ _ ∈ steps, e*(1/r)*b/T := by
        apply sum_le_sum
        intro j hj
        refine (herr j hj).trans ?_
        apply div_le_div_of_nonneg_right _ hT.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((le_div_iff₀ hr').2 (by simpa only [mul_comm] using (hRate j hj).2)) he) hb
      _ ≤ (r*T)*(e*(1/r)*b/T) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = e*b := by field_simp
  · simpa using mul_nonneg he hb

theorem weighted_path_error_isLittleO {ι : ℕ → Type*} (steps : (i : ℕ) → Finset (ι i))
    (error rate : (i : ℕ) → ι i → ℝ) (r T b e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ i in atTop,
      0 < T i ∧ 0 ≤ r i ∧ 0 ≤ b i ∧ 0 ≤ e i ∧
      ((steps i).card:ℝ) ≤ r i*T i ∧
      (∀ j ∈ steps i, 0 ≤ rate i j ∧ r i*rate i j ≤ 1) ∧
      (∀ j ∈ steps i, |error i j| ≤ e i*rate i j*b i/T i)) :
    Asymptotics.IsLittleO atTop (fun i => ∑ j ∈ steps i, error i j) b := by
  refine Asymptotics.IsLittleO.of_bound (fun c hc => ?_)
  filter_upwards [h,he.eventually (gt_mem_nhds hc)] with i hi hie
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hi.2.2.1]
  exact (weighted_path_error _ _ _ _ _ _ _ hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1
    hi.2.2.2.2.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2).trans
    (mul_le_mul_of_nonneg_right hie.le hi.2.2.1)

/-- Rescaling the normalization factor in one step is harmless even
when the total weight grows, provided the centered pairing has size b. -/
theorem weighted_step_scaled_error (rate T a b e : ℝ) (hRate : 0 ≤ rate)
    (hT : 0 < T) (_hb : 0 ≤ b) (he : |a| ≤ e*b) :
    |rate*a/T| ≤ e*rate*b/T := by
  rw [abs_div,abs_of_pos hT,abs_mul,abs_of_nonneg hRate]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left he hRate).trans_eq (by ring)) hT.le

end Location

namespace Location

open Finset Filter
open scoped Topology

/-- A stage estimate proved for every sequence of stages holds
uniformly over all stages at each sufficiently large index. -/
theorem uniformly_small_of_stage_sequences {A : ℕ → Type*}
    (S : (i : ℕ) → Finset (A i)) (e : (i : ℕ) → A i → ℝ)
    (h : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ j : (i : ℕ) → A (φ i), (∀ i, j i ∈ S (φ i)) →
        Tendsto (fun i => e (φ i) (j i)) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ j ∈ S i, |e i j| ≤ δ := by
  intro δ hδ
  by_contra! hBad
  have hBad' : ∃ᶠ i in atTop, ∃ j ∈ S i, δ < |e i j| := by
    simpa only [not_forall,not_le] using hBad
  obtain ⟨φ,hφ,hWitness⟩ := exists_seq_forall_of_frequently hBad'
  choose j hJ hErr using hWitness
  have he := h φ hφ j hJ
  have hsmall := (he.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < δ by simpa using hδ))).exists
  obtain ⟨i,hi⟩ := hsmall
  exact (hErr i).not_gt hi

end Location
