module

public import Mathlib.Analysis.Real.Sqrt
public import Joined.SparseLatticeIndex

@[expose] public section

/-! The two half-lattices of the truncated central split profile. -/

open Finset

noncomputable section

namespace Diffuse

theorem split_core_partition (μ σ c : ℝ) (h : ℕ) (hσ : 0 < σ)
    (hμ : h/3 ≤ μ ∧ μ ≤ h/2) (hc : 0 ≤ c ∧ c ≤ 1/3)
    (q : ℕ → ℝ) :
    let m := ⌈μ⌉₊
    let δ := 1/σ
    let a := ((m : ℝ)-μ)/σ
    let b := (μ+1-(m : ℝ))/σ
    let T := c*h/σ
    let Spos := (range (h+1-m)).filter (fun j : ℕ => a+δ*j < T)
    let Sneg := (range m).filter (fun j : ℕ => b+δ*j < T)
    let S := (range (h+1)).filter (fun j : ℕ => |(j : ℝ)-μ| < c*h)
    (0 ≤ a ∧ a ≤ δ) ∧ (0 ≤ b ∧ b ≤ δ) ∧
      (∑ j ∈ S, q j) = (∑ j ∈ Spos, q (m+j)) + (∑ j ∈ Sneg, q (m-1-j)) ∧
      (∀ j ∉ Spos, T ≤ a+δ*j) ∧ (∀ j ∉ Sneg, T ≤ b+δ*j) ∧
      (∀ j ∈ Spos, ((m+j : ℕ)-μ)/σ = a+δ*j) ∧
      (∀ j ∈ Sneg, ((m-1-j : ℕ)-μ)/σ = -(b+δ*j)) := by
  classical
  intro m δ a b T Spos Sneg S
  have hh : (0 : ℝ) ≤ h := by positivity
  have hμ₀ : 0 ≤ μ := by linarith [hμ.1]
  have hμh : μ ≤ h := by linarith [hμ.2]
  let Q (j : ℕ) := if |(j : ℝ)-μ| < c*h then q j else 0
  obtain ⟨ha,hb,hm,hQ,hr,hl⟩ := split_lattice_index μ σ hσ h hμ₀ hμh Q
  change 0 ≤ a ∧ a ≤ δ at ha
  change 0 ≤ b ∧ b ≤ δ at hb
  change m ≤ h at hm
  change (∑ j ∈ range (h+1), Q j) =
    (∑ j ∈ range m, Q (m-1-j)) + (∑ j ∈ range (h+1-m), Q (m+j)) at hQ
  change ∀ j : ℕ, ((m+j : ℕ)-μ)/σ = a+δ*j at hr
  change ∀ j < m, ((m-1-j : ℕ)-μ)/σ = -(b+δ*j) at hl
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hrt (j : ℕ) : |((m+j : ℕ) : ℝ)-μ| < c*h ↔ a+δ*j < T := by
    have he : |(((m+j : ℕ) : ℝ)-μ)/σ| = a+δ*j := by
      rw [hr j, abs_of_nonneg (add_nonneg ha.1 (mul_nonneg hδ (by positivity)))]
    rw [abs_div, abs_of_pos hσ] at he
    rw [← he]
    exact (div_lt_div_iff_of_pos_right hσ).symm
  have hlt (j : ℕ) (hj : j < m) :
      |((m-1-j : ℕ) : ℝ)-μ| < c*h ↔ b+δ*j < T := by
    have he : |(((m-1-j : ℕ) : ℝ)-μ)/σ| = b+δ*j := by
      rw [hl j hj, abs_neg, abs_of_nonneg (add_nonneg hb.1 (mul_nonneg hδ (by positivity)))]
    rw [abs_div, abs_of_pos hσ] at he
    rw [← he]
    exact (div_lt_div_iff_of_pos_right hσ).symm
  refine ⟨ha,hb,?_,?_,?_,fun j _ => hr j,fun j hj => hl j (mem_range.mp (mem_filter.mp hj).1)⟩
  · rw [show (∑ j ∈ S, q j) = ∑ j ∈ range (h+1), Q j by exact sum_filter _ _]
    rw [hQ, add_comm]
    congr 1
    · unfold Spos
      rw [sum_filter]
      exact sum_congr rfl (fun j _ => ite_congr (propext (hrt j)) (fun _ => rfl) (fun _ => rfl))
    · unfold Sneg
      rw [sum_filter]
      exact sum_congr rfl (fun j hj => ite_congr (propext (hlt j (mem_range.mp hj)))
        (fun _ => rfl) (fun _ => rfl))
  · intro j hj
    by_contra! hn
    have hj' : h+1-m ≤ j := by
      by_contra! hj'
      exact hj (mem_filter.mpr ⟨mem_range.mpr hj',hn⟩)
    have hmn : (h : ℝ) ≤ m+j := by exact_mod_cast (show h ≤ m+j by omega)
    have hch : c*(h : ℝ) ≤ h-μ := by
      linarith [mul_le_mul_of_nonneg_right hc.2 hh,hμ.2]
    rw [← hr j] at hn
    apply not_lt_of_ge _ hn
    dsimp only [T]
    apply (div_le_div_iff_of_pos_right hσ).mpr
    push_cast
    linarith
  · intro j hj
    by_contra! hn
    have hj' : m ≤ j := by
      by_contra! hj'
      exact hj (mem_filter.mpr ⟨mem_range.mpr hj',hn⟩)
    have hmn : (m : ℝ) ≤ j := by exact_mod_cast hj'
    have hch : c*(h : ℝ) ≤ μ := (mul_le_mul_of_nonneg_right hc.2 hh).trans (by linarith [hμ.1])
    dsimp [T,b,δ] at hn
    rw [one_div_mul_eq_div, ← add_div] at hn
    have hz := (div_lt_div_iff_of_pos_right hσ).mp hn
    linarith

end Diffuse
