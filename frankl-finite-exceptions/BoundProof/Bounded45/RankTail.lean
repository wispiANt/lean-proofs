module

public import BoundProof.Bounded45.Localisation
public import BoundProof.First45.Localise
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone

@[expose] public section

/-! The uniform geometric bound for exceptional large ranks in §6. -/

namespace Bounded45

open Filter Finset First45
open scoped BigOperators Topology

theorem largeRank_card_le {n d r t j : ℕ} {c : ℝ} (hc : 1 < c) (hd : d ≤ n)
    (hm : t + r * j ≤ n)
    (hmean : c * j ≤ (d : ℝ) * (t + r * j) / n) :
    ((rk n d (n - t - r * j) j).card : ℝ) ≤ (n.choose d : ℝ) *
      Real.exp (-(c - 1 - Real.log c) * j) := by
  classical
  have hcut : n - (t + r * j) = n - t - r * j := by omega
  have hexp := out_tail (n := n) (a := 0) (g := d) (P := n)
    (y := t + r * j) (c := (j : ℝ)) (β := Real.log c)
    le_rfl (by simp) hd (Real.log_nonneg hc.le) hm
  have hlayer : rk n d n 0 = (range n).powersetCard d := by
    unfold rk
    apply filter_eq_self.mpr
    intro X hX
    simp [sdiff_eq_empty_iff_subset.mpr (mem_powersetCard.mp hX).1]
  simp only [Nat.zero_add, hlayer, card_powersetCard, card_range, hcut] at hexp
  have hcover : rk n d (n - t - r * j) j ⊆
      ((range n).powersetCard d).filter
        (fun X => (((X ∩ range n) ∩ Ico (n - t - r * j) n).card : ℝ) ≤ j) := by
    intro X hX
    obtain ⟨hXd, hXrank⟩ := mem_filter.mp hX
    have hXs := (mem_powersetCard.mp hXd).1
    refine mem_filter.mpr ⟨hXd, ?_⟩
    rw [inter_eq_left.mpr hXs]
    have he : X ∩ Ico (n - t - r * j) n = X \ range (n - t - r * j) := by
      apply Finset.ext
      intro x
      have hxn : x ∈ X → x < n := fun h => mem_range.mp (hXs h)
      simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range, not_lt]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hxn h.1⟩⟩
    rw [he, hXrank]
  refine (Nat.cast_le.mpr (card_le_card hcover)).trans (hexp.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  have hcpos : 0 < c := by linarith
  rw [Real.exp_neg, Real.exp_log hcpos]
  push_cast
  have hneg : c⁻¹ - 1 ≤ 0 := sub_nonpos.mpr (inv_le_one_of_one_le₀ hc.le)
  calc
    _ ≤ (c⁻¹ - 1) * (c * j) + Real.log c * j := by
      exact add_le_add_left (mul_le_mul_of_nonpos_left hmean hneg) _
    _ = _ := by field_simp; ring

/-- A single rank cutoff makes the union of all higher feasible classes
negligible whenever the population ratio is bounded away from one. -/
theorem largeRanks_negligible {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ n d r t : ℕ, d ≤ n → c ≤ (r : ℝ) * d / n →
      (((Ico (J + 1) (d + 1)).filter fun j => t + r * j ≤ n).biUnion
        (fun j => rk n d (n - t - r * j) j)).card ≤ ε * (n.choose d : ℝ) := by
  classical
  let ρ := Real.exp (-(c - 1 - Real.log c))
  have hc₀ : 0 < c := by linarith
  have hρ₀ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.mpr (by
    linarith [Real.log_lt_sub_one_of_pos hc₀ hc.ne'])
  have hlim : Tendsto (fun i : ℕ => ρ ^ i / (1 - ρ)) atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).div_const (1 - ρ)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim.eventually_le_const hε)
  refine ⟨J, fun n d r t hd hratio => ?_⟩
  let I := Ico (J + 1) (d + 1)
  let E := I.filter fun j => t + r * j ≤ n
  let A j := rk n d (n - t - r * j) j
  change ((E.biUnion A).card : ℝ) ≤ ε * (n.choose d : ℝ)
  have hcard : ((E.biUnion A).card : ℝ) ≤ ∑ j ∈ E, ((A j).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := E) (t := A))
  have hbound (j : ℕ) (hj : j ∈ E) : ((A j).card : ℝ) ≤ (n.choose d : ℝ) * ρ ^ j := by
    rw [show ρ ^ j = Real.exp (-(c - 1 - Real.log c) * j) by
      dsimp only [ρ]
      rw [← Real.exp_nat_mul, mul_comm]]
    have hm := (mem_filter.mp hj).2
    have hμ : c * j ≤ (d : ℝ) * (t + r * j) / n := by
      calc
        _ ≤ ((r : ℝ) * d / n) * j :=
          mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
        _ = (d : ℝ) * (r * j) / n := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Nat.cast_nonneg t)) (Nat.cast_nonneg d)) (Nat.cast_nonneg n)
    exact largeRank_card_le hc hd hm hμ
  calc
    _ ≤ ∑ j ∈ E, ((A j).card : ℝ) := hcard
    _ ≤ ∑ j ∈ E, (n.choose d : ℝ) * ρ ^ j := sum_le_sum hbound
    _ ≤ ∑ j ∈ I, (n.choose d : ℝ) * ρ ^ j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (n.choose d : ℝ) * ∑ j ∈ I, ρ ^ j := by rw [mul_sum]
    _ ≤ (n.choose d : ℝ) * (ρ ^ (J + 1) / (1 - ρ)) :=
      mul_le_mul_of_nonneg_left (geom_far hρ₀ hρ₁ _ _) (Nat.cast_nonneg _)
    _ ≤ ε * (n.choose d : ℝ) := by
      rw [mul_comm (n.choose d : ℝ)]
      exact mul_le_mul_of_nonneg_right (hJ _ (by omega)) (Nat.cast_nonneg _)

end Bounded45
