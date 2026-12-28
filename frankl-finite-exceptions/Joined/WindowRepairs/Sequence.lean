module

public import Joined.WindowRepairs.HighScore

@[expose] public section

/-! The data of §11 along a sequence, in the finite form used here. -/

namespace WindowRepairs

open Finset Filter Window WindowHomogeneous Window.Location
open scoped BigOperators Topology

/-- `supp f`. -/
noncomputable def support (s : HomogeneousSequence) (i : ℕ) : Family (s.N i) :=
  open Classical in univ.filter fun X => 0 < s.test i X

variable {s : HomogeneousSequence} {i : ℕ}

theorem mem_support {X : Row (s.N i)} : X ∈ support s i ↔ 0 < s.test i X := by
  simp [support]

theorem scores_of_good (h : Good s i) : Scores (s.r i) (s.d i) (s.coeff i) (s.tau i) where
  card := rfl
  two_le := h.two_le
  d_pos := h.d_pos
  mono := h.scores.1
  zero := h.scores.2.1
  norm := square_sum h
  bound := abs_coeff_le

theorem support_closed (h : Good s i) : ClosedOn (s.d i) (support s i) := by
  intro X hX hA x hx y hy hxy
  exact mem_support.mpr ((mem_support.mp hA).trans_le (h.shifted.2 X hX x hx y hy hxy))

/-- `P(𝖡_x) ≤ 𝖣/x`. -/
theorem failing_dens (h : Good s i) {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    dens (s.d i) (failing (support s i) (s.coeff i) (s.d i) x) ≤ s.discrepancy i/x := by
  rw [le_div_iff₀ hx,mul_comm]
  unfold dens
  rw [← rowAvg_mul]
  refine rowAvg_mono fun X hX hc => ?_
  have hm : 0 ≤ min 1 |s.V i X| := le_min zero_le_one (abs_nonneg _)
  by_cases hf : X ∈ failing (support s i) (s.coeff i) (s.d i) x
  · obtain ⟨_,h₁,h₂⟩ := mem_failing.mp hf
    have h₃ := (h.test_mem (mem_powersetCard.mpr ⟨hX,hc⟩)).1
    have h₄ : s.test i X = 0 := le_antisymm (not_lt.mp fun hh => h₁ (mem_support.mpr hh)) h₃
    have h₅ : s.threshold i X = 1 := by
      unfold HomogeneousSequence.threshold; exact ite_eq_left (hx.le.trans h₂)
    rw [ind_true hf,h₄,h₅]
    have : x ≤ min 1 |s.V i X| := le_min hx₁ (h₂.trans (le_abs_self _))
    norm_num; exact ⟨hx₁,h₂.trans (le_abs_self _)⟩
  · rw [ind_false hf,mul_zero]
    exact mul_nonneg (abs_nonneg _) hm

theorem eventually_card {ε : ℝ} (hs : s.Valid ε) (n : ℕ) : ∀ᶠ i in atTop, n ≤ s.N i := by
  filter_upwards [hs.1.eventually_ge_atTop 1,hs.2.1.eventually_ge_atTop n] with i h₁ h₂
  exact h₂.trans (Nat.le_mul_of_pos_left _ h₁)

theorem exp_neg_le {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1/x := by
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

end WindowRepairs
