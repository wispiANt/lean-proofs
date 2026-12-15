module

public import DL21.Outer

@[expose] public section

noncomputable section
open Finset Metric
open scoped Classical
namespace DL21

lemma cluster (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : Finset ℂ, B.card = k ∧ ∀ y ∈ B, ‖y‖ < ε := by
  let f : ℕ → ℂ := fun i => ↑((i : ℝ) * ε / k)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hf : StrictMono (fun i : ℕ => (i : ℝ) * ε / k) := by
    intro i j h
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) hε) hk'
  refine ⟨(range k).image f, ?_, ?_⟩
  · rw [card_image_of_injective _ (show Function.Injective f from Complex.ofReal_injective.comp hf.injective), card_range]
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  unfold f
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hk', mul_comm ε]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast mem_range.mp hi) hε

lemma assembled {k m : ℕ} (hm : m+1 = 6*k) :
    ∃ X : Finset ℂ, X.card = 7*k-1 ∧ Cap X k := by
  let A := outer m
  let D := diam (A : Set ℂ)
  obtain ⟨hl, hu⟩ : 1 < D ∧ D < 2 := outer_diam hm
  obtain ⟨B,hB,hsmall⟩ := cluster k (by omega) (min ((1-D/2)/2) (D-1))
    (lt_min (by linarith) (by linarith))
  have sep (x : ℂ) (hx : x ∈ A) (y : ℂ) (hy : y ∈ B) : D/2 < dist x y := by
    rw [dist_eq_norm]
    exact lt_of_lt_of_le (by rw [outer_norm hx]; linarith [(lt_min_iff.mp (hsmall y hy)).1]) (norm_sub_norm_le x y)
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have := sep x hx x hy
    rw [dist_self] at this
    linarith
  have ub (x : ℂ) (hx : x ∈ A ∪ B) (y : ℂ) (hy : y ∈ B) : dist x y ≤ D := by
    rw [dist_eq_norm]
    apply (norm_sub_le _ _).trans
    rcases mem_union.mp hx with ha|hb
    · rw [outer_norm ha]
      linarith [(lt_min_iff.mp (hsmall y hy)).2]
    · linarith [(lt_min_iff.mp (hsmall x hb)).1, (lt_min_iff.mp (hsmall y hy)).1]
  have hd : diam (↑(A ∪ B : Finset ℂ) : Set ℂ) = D := by
    apply le_antisymm
    · apply diam_le_of_forall_dist_le (by linarith)
      intro x hx y hy
      rcases mem_union.mp (show y ∈ (A ∪ B : Finset ℂ) from hy) with ya|yb
      · rcases mem_union.mp (show x ∈ (A ∪ B : Finset ℂ) from hx) with xa|xb
        · exact dist_le_diam_of_mem A.finite_toSet.isBounded xa ya
        rw [dist_comm]
        exact ub y hy x xb
      exact ub x hx y yb
    · exact diam_mono (coe_subset.mpr subset_union_left) (A ∪ B : Finset ℂ).finite_toSet.isBounded
  refine ⟨A ∪ B, ?_, ?_⟩
  · rw [card_union_of_disjoint disj, hB, show A.card = m from outer_card m]
    omega
  intro Y hY hdiam
  rw [hd] at hdiam
  by_cases h : ∃ x ∈ Y, x ∈ A
  · obtain ⟨x,hx,ha⟩ := h
    apply outer_small hm _ (hdiam.trans (by linarith))
    intro y hy
    rcases mem_union.mp (hY hy) with ya|yb
    · exact ya
    exact ((sep x ha y yb).not_ge
      ((dist_le_diam_of_mem Y.finite_toSet.isBounded hx hy).trans hdiam)).elim
  apply le_trans _ hB.le
  apply card_le_card
  intro y hy
  exact (mem_union.mp (hY hy)).resolve_left (fun ha => h ⟨y,hy,ha⟩)

end DL21
