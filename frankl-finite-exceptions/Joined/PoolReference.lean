module

public import Joined.PoolProcess
public import Joined.PoolStepReference

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

theorem pool_step_le_level {p v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (o : PoolStepOutcome) :
    poolStepMass p v u o ≤ intervalUpper v u o.2 - intervalLower v u o.2 := by
  rw [← pool_step_level_mass]
  rcases o with ⟨x,j⟩
  cases x
  · exact le_add_of_nonneg_left (pool_step_mass_nonnegative hv hvu hu _)
  · exact le_add_of_nonneg_right (pool_step_mass_nonnegative hv hvu hu _)

theorem pool_level_nonnegative {b u : ℝ} (hb : 0 ≤ b) (hbu : b ≤ u) (hu : u ≤ 1)
    (j : PoolLevel) : 0 ≤ intervalUpper b u j - intervalLower b u j := by
  fin_cases j <;> simp [intervalUpper, intervalLower, hb, hbu, hu]

theorem pool_reference_law {p v u b : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (hb : 0 ≤ b) (hbu : b ≤ u) :
    Window.IsFiniteLaw (univ : Finset PoolStepOutcome) (poolStepReference p v u b) := by
  refine ⟨fun o _ => ?_, ?_⟩
  · unfold poolStepReference
    apply mul_nonneg (pool_level_nonnegative hb hbu hu _)
    split
    · split <;> norm_num
    · exact div_nonneg (pool_step_mass_nonnegative hv hvu hu _)
        (pool_level_nonnegative hv hvu hu _)
  · rw [Fintype.sum_prod_type_right]
    have he (j : PoolLevel) : (∑ x : Bool, poolStepReference p v u b (x,j)) =
        intervalUpper b u j - intervalLower b u j := by
      rw [show (univ : Finset Bool) = {true,false} by decide]
      simpa using pool_step_reference_level p v u b j
    rw [sum_congr rfl (fun j _ => he j)]
    norm_num [intervalUpper, intervalLower, Fin.sum_univ_succ]

theorem pool_step_reference_self {p b u : ℝ} (hb : 0 ≤ b) (hbu : b ≤ u) (hu : u ≤ 1) :
    poolStepReference p b u b = poolStepMass p b u := by
  funext o
  let s := intervalUpper b u o.2 - intervalLower b u o.2
  have hs := pool_step_le_level (p := p) hb hbu hu o
  change _ ≤ s at hs
  change s * (if s = 0 then _ else _) = _
  by_cases h : s = 0
  · rw [ite_eq_left h, h, zero_mul]
    exact (le_antisymm (by simpa [h] using hs) (pool_step_mass_nonnegative hb hbu hu _)).symm
  · rw [ite_eq_right h]
    change s * (poolStepMass p b u o / s) = _
    rw [mul_div_left_comm, div_self h, mul_one]

theorem pool_step_reference_positive {p v u b : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (hb : 0 < b) (hbu : b < u) (o : PoolStepOutcome) (ho : 0 < poolStepMass p v u o) :
    0 < poolStepReference p v u b o := by
  have hs := ho.trans_le (pool_step_le_level hv hvu hu o)
  dsimp only [poolStepReference]
  rw [ite_eq_right hs.ne']
  refine mul_pos ?_ (div_pos ho hs)
  rcases o with ⟨x,j⟩
  fin_cases j
  · simpa [intervalUpper, intervalLower] using hb
  · simpa [intervalUpper, intervalLower] using sub_pos.mpr hbu
  · simpa [intervalUpper, intervalLower] using hs

theorem bit_entropy_eq (p a : ℝ) :
    relativeEntropy (univ : Finset Bool) (bitTransition p) (bitTransition a) =
      poolDivergence p a + poolDivergence (1-p) (1-a) := by
  rw [relativeEntropy, show (univ : Finset Bool) = {true,false} by decide]
  simp [bitTransition, poolDivergence]
  ring

theorem bit_law {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    Window.IsFiniteLaw (univ : Finset Bool) (bitTransition a) := by
  refine ⟨fun b _ => ?_, ?_⟩
  · cases b <;> simp [bitTransition, ha, sub_nonneg.mpr ha₁]
  · rw [show (univ : Finset Bool) = {true,false} by decide]
    simp [bitTransition]

theorem bit_entropy_nonnegative {p a : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (h₀ : a = 0 → p = 0) (h₁ : a = 1 → p = 1) :
    0 ≤ relativeEntropy (univ : Finset Bool) (bitTransition p) (bitTransition a) := by
  have hl := bit_law hp hp₁
  have hr := bit_law ha ha₁
  have hh := entropy_log_sum univ _ _ hl.1 hr.1 (fun b _ hb => by
    cases b
    · have h : a < 1 := by
        by_contra! h
        have he := h₁ (le_antisymm ha₁ h)
        simp [bitTransition, he] at hb
      simp [bitTransition, sub_pos.mpr h]
    · have h : 0 < a := by
        by_contra! h
        have he := h₀ (le_antisymm h ha)
        simp [bitTransition, he] at hb
      simp [bitTransition, h])
  rw [hl.2, hr.2] at hh
  simpa only [div_self one_ne_zero, Real.log_one, mul_zero] using hh

noncomputable def poolReference {M : ℕ} (initial : PoolCounts) (R : ℝ) (p : (Fin M → Bool) → ℝ)
    (i : ℕ) (h : Fin i → PoolStepOutcome) : PoolStepOutcome → ℝ :=
  let s := poolHistoryState initial R i h
  let c := poolInputProb p i (Prod.fst ∘ h)
  let u := poolRate s.pool (M-i)
  poolStepReference c (min u (s.selectionThreshold R (M-i) c)) u
    (min u (poolRate s.selected (M-i)))

theorem pool_reference_is_law {M : ℕ} (initial : PoolCounts) (R : ℝ) (p : (Fin M → Bool) → ℝ)
    (i : ℕ) (h : Fin i → PoolStepOutcome) :
    Window.IsFiniteLaw (univ : Finset PoolStepOutcome) (poolReference initial R p i h) := by
  have hu := pool_rate_bounds (poolHistoryState initial R i h).pool (M-i)
  apply pool_reference_law _ (min_le_left _ _) hu.2 _ (min_le_left _ _)
  · apply le_min hu.1
    unfold PoolCounts.selectionThreshold
    split
    · positivity
    · exact (coupled_pool_threshold_bounds (by positivity)).1
  · exact le_min hu.1 (pool_rate_bounds _ _).1

theorem pool_reference_transition {M : ℕ} {initial : PoolCounts} {R : ℝ} {p : (Fin M → Bool) → ℝ}
    {i : ℕ} {h : Fin i → PoolStepOutcome}
    (hv : (poolHistoryState initial R i h).Valid (M-i)) :
    let s := poolHistoryState initial R i h
    let c := poolInputProb p i (Prod.fst ∘ h)
    poolReference initial R p i h =
      poolStepReference c (s.selectionThreshold R (M-i) c) ((s.pool : ℝ) / (M-i : ℕ))
        ((s.selected : ℝ) / (M-i : ℕ)) := by
  dsimp only
  dsimp only [poolReference]
  rw [pool_rate_eq hv.2.2.1, pool_rate_eq (hv.2.1.trans hv.2.2.1),
    min_eq_right (pool_selection_threshold_bounds hv).2,
    min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hv.2.1) (by positivity))]

end WindowCompare
