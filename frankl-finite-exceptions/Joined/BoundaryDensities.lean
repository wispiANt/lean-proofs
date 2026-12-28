module

public import Joined.ArcProbability
public import Joined.RankWindowNumerics

@[expose] public section

open Finset Filter Window

namespace WindowRanks

/-- Rejection decreases as the cut rank moves farther to the left.
Feasibility is needed only at the deepest rank. -/
theorem negative_rejection_antitone {a : Parameters} (v : Split a) (D : Family a.n)
    (hD : Shifted D) (hm : v.m ≤ a.n) (hK : v.K ≤ a.d)
    (hKm : v.K ≤ v.m) (hg : 0 < v.g)
    {i j : ℕ} (hij : i ≤ j) (hj : (v.rank (-(j : ℤ))).Nonempty) :
    v.reject D j ≤ v.reject D i := by
  obtain ⟨hc, _, _, hN⟩ := Window.rank_bounds hm hK hj
  have hstep (l : ℕ) (hl : l + 1 ≤ j) : v.reject D (l + 1) ≤ v.reject D l := by
    have hne : (v.rank (-((l + 1 : ℕ) : ℤ))).Nonempty := by
      apply rank_nonempty_of_bounds hm hK <;> push_cast <;> omega
    exact reject_succ_le_of_nonempty_rank v D hD hm hKm hg l hne.choose hne.choose_spec
  have he (k : ℕ) (hik : i ≤ k) : k ≤ j → v.reject D k ≤ v.reject D i := by
    induction k, hik using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hik ih =>
      intro hk
      exact (hstep k hk).trans (ih (Nat.le_of_succ_le hk))
  exact he j hij le_rfl

/-- The missing density at depth l is controlled by the shallower
half-window, where shiftedness makes rejection at least as large. -/
theorem missing_rank_from_shallower_band {a : Parameters} (v : Split a) (D : Family a.n)
    (l : ℕ) (hl : l ≤ v.K) (w : ℝ) (hw : 0 ≤ w)
    (hW : ∀ j ∈ Ioc (l / 2) l, w ≤ v.W (-(j : ℤ)))
    (hd : ∀ j ∈ Ioc (l / 2) l, v.reject D l ≤ v.reject D j) :
    ((l - l / 2 : ℕ) : ℝ) * (w * v.reject D l) ≤ v.lowerMissing D 0 := by
  let R := Ioc (l / 2) l
  have hR : R.card = l - l / 2 := Nat.card_Ioc _ _
  have H : R ⊆ Icc 0 v.K := by
    intro j hj
    exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Ioc.mp hj).2.trans hl⟩
  rw [lowerMissing_eq_sum_rank_mass, ← hR, ← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ ∑ j ∈ R, v.W (-(j : ℤ)) * v.reject D j :=
      sum_le_sum fun j hj => mul_le_mul (hW j hj) (hd j hj)
        (by unfold Split.reject; positivity) (hw.trans (hW j hj))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg H
      (by intro j _ _; unfold Split.W Split.reject; positivity)

/-- Pointwise missing-density bound in §22.4 from the total missing mass
and lower bounds for the local rank weights. -/
theorem missing_density_from_mass {a : Parameters} (v : Split a) (D : Family a.n)
    (hD : Shifted D) (hm : v.m ≤ a.n) (hK : v.K ≤ a.d)
    (hKm : v.K ≤ v.m) (hg : 0 < v.g)
    (l : ℕ) (hl : 1 ≤ l) (hdepth : l ≤ v.K)
    (w s A : ℝ) (hw : 0 < w)
    (hW : ∀ j ∈ Ioc (l / 2) l, w ≤ v.W (-(j : ℤ)))
    (hmissing : v.lowerMissing D 0 ≤ A * s * w) :
    v.reject D l ≤ 2 * A * s / l := by
  have hL : l ∈ Ioc (l / 2) l := mem_Ioc.mpr ⟨by omega, le_rfl⟩
  have hWl : 0 < v.W (-(l : ℤ)) := hw.trans_le (hW l hL)
  have hne : (v.rank (-(l : ℤ))).Nonempty := by
    by_contra H
    have hh := not_nonempty_iff_eq_empty.mp H
    rw [Split.W, hh, card_empty, Nat.cast_zero, zero_div] at hWl
    exact lt_irrefl _ hWl
  have hh := missing_rank_from_shallower_band v D l hdepth w hw.le hW
    (fun j hj => negative_rejection_antitone v D hD hm hK hKm hg (mem_Ioc.mp hj).2 hne)
  have h₁ : (l : ℝ) ≤ 2 * ((l - l / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show l ≤ 2 * (l - l / 2) by omega)
  have hre : 0 ≤ v.reject D l := by unfold Split.reject; positivity
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hw.le hre))
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < l by omega) : (0 : ℝ) < l)).mpr
  apply le_of_mul_le_mul_right _ hw
  nlinarith only [h₂, hh, hmissing]

end WindowRanks
