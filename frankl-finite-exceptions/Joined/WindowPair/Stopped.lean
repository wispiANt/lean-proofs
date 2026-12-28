module

public import Joined.WindowPair.Sides

@[expose] public section

/-! `V_A(T)1{b≤T}` is a function of `A` from `b` on. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

variable {d k N : ℕ} {l R u κ τ : ℝ} {v : Fin N → ℝ} {f : Finset (Fin N) → ℝ}
  {P : Measure (Trial d k N l)}

theorem Sees.lim {I : Set ℝ} {φ : ℕ → Trial d k N l → ℝ} (h : ∀ n, Sees P I (φ n))
    {ψ : Trial d k N l → ℝ} {D : ℝ} (hD : 0 ≤ D) (hψ : ∀ ω, |ψ ω| ≤ D)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => φ n ω) atTop (𝓝 (ψ ω))) : Sees P I ψ := by
  choose F h₁ h₂ h₃ using h
  refine ⟨fun n y => max (-D) (min D (limsup (fun j => F j n y) atTop)),fun n =>
    measurable_const.max (measurable_const.min (Measurable.limsup fun j => h₁ j n)),
    ⟨D,fun n y => abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩⟩,?_⟩
  filter_upwards [hl,ae_all_iff.mpr h₃] with ω h h'
  simp only [h'] at h
  rw [h.limsup_eq,min_eq_right (abs_le.mp (hψ ω)).2,max_eq_right (abs_le.mp (hψ ω)).1]

/-- The largest point of the grid `b+j/(n+1)` up to `t`. -/
noncomputable def gridIx (b : ℝ) (n : ℕ) (t : ℝ) : ℕ := ⌊(t-b)*(n+1)⌋₊

theorem grid_le {b t : ℝ} (n : ℕ) (h : b ≤ t) : b+gridIx b n t/(n+1) ≤ t := by
  have h₀ : (0:ℝ) < n+1 := by positivity
  have := Nat.floor_le (a := (t-b)*(n+1)) (mul_nonneg (by linarith) h₀.le)
  have : (gridIx b n t:ℝ)/(n+1) ≤ t-b := (div_le_iff₀ h₀).mpr this
  linarith

theorem grid_tendsto {b t : ℝ} (h : b ≤ t) :
    Tendsto (fun n : ℕ => b+gridIx b n t/(n+1)) atTop (𝓝[≤] t) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => grid_le n h⟩
  have h₁ : Tendsto (fun n : ℕ => t-1/((n:ℝ)+1)) atTop (𝓝 (t-0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds (fun n => ?_)
    fun n => grid_le n h
  have h₀ : (0:ℝ) < n+1 := by positivity
  have := Nat.lt_floor_add_one ((t-b)*(n+1))
  have h₂ : t-b < ((gridIx b n t:ℝ)+1)/(n+1) := (lt_div_iff₀ h₀).mpr this
  rw [add_div] at h₂
  change t-1/((n:ℝ)+1) ≤ b+gridIx b n t/(n+1)
  linarith

theorem stateA_grid (x : PState d k N l) {b t : ℝ} (h : b ≤ t) :
    ∀ᶠ n : ℕ in atTop, stateA x (b+gridIx b n t/(n+1)) = stateA x t := by
  have := (grid_tendsto h).eventually (movedSlots_left (fun i => (x.2 i).1) t)
  filter_upwards [this] with n hn
  simp only [stateA,pathAt,hn]

theorem sees_stopped (hv : ∀ x, |v x| ≤ τ) (hτ : 0 ≤ τ) {b : ℝ} (hb : b ∈ Set.Icc (-R) R)
    (hb' : -R < b) : Sees P (Set.Icc b R) fun ω =>
      setScore v (stateA ω.1 (cutA R f ω))*(if b ≤ cutA R f ω then 1 else 0) := by
  have hR : 0 ≤ R := by linarith [hb.2]
  let x (n j : ℕ) : ℝ := b+j/(n+1)
  let I (n : ℕ) : Finset ℕ := (range (gridIx b n R+1)).filter fun j => x n j ≤ R
  refine Sees.lim (φ := fun n ω => (∑ j ∈ I n, setScore v (stateA ω.1 (x n j))*
    (if gridIx b n (max b (cutA R f ω)) = j then 1 else 0))*(if b ≤ cutA R f ω then 1 else 0))
    (fun n => (Sees.sum _ fun j hj => ?_).mul (sees_ge hb hb')) (D := N*τ) (by positivity)
    (fun ω => ?_) (Eventually.of_forall fun ω => ?_)
  · have hx : x n j ∈ Set.Icc b R := by
      refine ⟨?_,(mem_filter.mp hj).2⟩
      change b ≤ b+j/(n+1); have : (0:ℝ) ≤ j/(n+1) := by positivity
      linarith
    refine (sees_score hv hτ hx).mul
      (sees_max hb (g := fun t => if gridIx b n t = j then 1 else 0) ?_ (D := 1) fun t _ => ?_)
    · refine Measurable.ite ?_ measurable_const measurable_const
      have : Measurable (gridIx b n) :=
        Nat.measurable_floor.comp ((measurable_id.sub_const b).mul_const _)
      exact this (measurableSet_singleton j)
    · split_ifs <;> simp
  · split_ifs
    · rw [mul_one]; exact setScore_le hv hτ _
    · rw [mul_zero,abs_zero]; positivity
  · split_ifs with h
    · simp only [mul_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [stateA_grid ω.1 h] with n hn
      have hT := (cutoff_mem hR f ω.2.1 (stateA ω.1)).2
      rw [max_eq_right h,sum_eq_single (gridIx b n (cutA R f ω))]
      · rw [if_pos rfl,mul_one]; exact congrArg _ hn.symm
      · intro j _ hj; rw [if_neg (Ne.symm hj),mul_zero]
      · refine fun hc => absurd (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩) hc
        · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right (sub_le_sub_right hT b) (by positivity))
        · exact (grid_le n h).trans hT
    · simp only [mul_zero]; exact tendsto_const_nhds

end WindowPair
