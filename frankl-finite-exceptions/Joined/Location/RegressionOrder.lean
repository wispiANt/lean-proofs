module

public import Joined.Location.CellProjection
public import Joined.Window.Basic

@[expose] public section

namespace Window.Location

open Finset LastTools

theorem map_swap_of_mem_notMem {L : ℕ} (X : Row L) (x y : Fin L)
    (hx : x ∈ X) (hy : y ∉ X) (hxy : x ≠ y) :
    X.map (Equiv.swap x y).toEmbedding = rightShift X x y := by
  ext u
  simp only [rightShift,mem_insert,mem_erase,mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_def]
  split_ifs with hu hv
  · subst u
    simp [hy,hxy]
  · subst u
    simp [hx]
  · simp [hu,hv]

private theorem map_swap_of_mem_iff {L : ℕ} (X : Row L) (x y : Fin L)
    (hm : x ∈ X ↔ y ∈ X) : X.map (Equiv.swap x y).toEmbedding = X := by
  ext u
  simp only [mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · simpa [h₁] using hm.symm
  · simpa [h₂] using hm
  · rfl

/-- Conditioning on a larger label increases the expectation of a shifted
test, even on a slice restricted to a subset of the labels. -/
theorem inclusion_weighted_mean_monotone_on {L d : ℕ} (M : Row L) (f : Test L)
    (hf : ∀ X ⊆ M, X.card = d → ∀ x ∈ X, ∀ y ∈ M, y ∉ X → x < y →
      f X ≤ f (rightShift X x y)) (x y : Fin L) (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≤ y) :
    smean M d (fun X => if x ∈ X then f X else 0) ≤
      smean M d (fun X => if y ∈ X then f X else 0) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  let π := Equiv.swap x y
  have hπ := _root_.Location.swap_preserves_population M hx hy
  rw [← _root_.Location.smean_map_permutation M d π hπ (fun X => if x ∈ X then f X else 0)]
  apply smean_mono
  intro X hXM hXd
  have he : x ∈ X.map π.toEmbedding ↔ y ∈ X := by simp [π]
  simp only [he]
  split_ifs with hy'
  · by_cases hx' : x ∈ X
    · rw [map_swap_of_mem_iff X x y (by simp [hx',hy'])]
    · let Y := X.map π.toEmbedding
      have hxY : x ∈ Y := he.mpr hy'
      have hyY : y ∉ Y := by simpa [Y,π] using hx'
      have hY : Y ⊆ M := by
        change X.map π.toEmbedding ⊆ M
        exact hπ ▸ map_subset_map.mpr hXM
      have hYd : Y.card = d := by rw [show Y = X.map π.toEmbedding from rfl,card_map,hXd]
      have h := hf Y hY hYd _ hxY _ hy hyY hlt
      have hEq := map_swap_of_mem_notMem Y x y hxY hyY hlt.ne
      have hback : Y.map π.toEmbedding = X := by
        dsimp [Y,π]
        rw [map_map, show (Equiv.swap x y).toEmbedding.trans
          (Equiv.swap x y).toEmbedding = Function.Embedding.refl (Fin L) by ext z; simp, map_refl]
      rw [← hEq, show Equiv.swap x y = π from rfl, hback] at h
      exact h
  · exact le_rfl

theorem inclusion_weighted_mean_monotone {L d : ℕ} (M : Row L) (f : Test L)
    (hf : ShiftedTest (d := d) f) (x y : Fin L) (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≤ y) :
    smean M d (fun X => if x ∈ X then f X else 0) ≤
      smean M d (fun X => if y ∈ X then f X else 0) :=
  inclusion_weighted_mean_monotone_on M f
    (fun X _ hX x hx y _ hy hxy => hf.2 X (mem_slice.mpr hX) x hx y hy hxy) x y hx hy hxy

theorem shifted_regression_monotone {L d : ℕ} (M : Row L) (f : Test L)
    (hf : ShiftedTest (d := d) f) (x y : Fin L) (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≤ y) :
    _root_.Location.regressionCoeff M d f x ≤ _root_.Location.regressionCoeff M d f y := by
  unfold _root_.Location.regressionCoeff
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (div_le_div_of_nonneg_right (inclusion_weighted_mean_monotone M f hf x y hx hy hxy)
      (by positivity)) _) (Real.sqrt_nonneg _)

/-- Conditioning a restricted rank on its largest available label
being present only improves a shifted test. -/
theorem largest_label_conditioning_on {L d : ℕ} (M : Row L) (g : Test L)
    (hg : ∀ X ⊆ M, X.card = d → ∀ x ∈ X, ∀ y ∈ M, y ∉ X → x < y →
      g X ≤ g (rightShift X x y)) (hd : 0 < d) (hdM : d < M.card)
    (x : Fin L) (hx : x ∈ M) (hmax : ∀ i ∈ M, i ≤ x) :
    smean M d g ≤
      (smean M d (fun X => if x ∈ X then g X else 0))/((d:ℝ)/M.card) := by
  let b := _root_.Location.regressionCoeff M d g
  have hc : (∑ i ∈ M, b i) = 0 := _root_.Location.regression_coeff_centered M d hd hdM g
  have hmono (i : Fin L) (hi : i ∈ M) : b i ≤ b x :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right
      (div_le_div_of_nonneg_right (inclusion_weighted_mean_monotone_on M g hg i x hi hx (hmax i hi))
        (by positivity)) _) (Real.sqrt_nonneg _)
  have hm := sum_le_sum hmono
  change _ ≤ ∑ _ ∈ M, b x at hm
  rw [hc,sum_const,nsmul_eq_mul] at hm
  have hM : (0:ℝ) < M.card := by exact_mod_cast M.card_pos.mpr ⟨x,hx⟩
  have hb := nonneg_of_mul_nonneg_right hm hM
  unfold b _root_.Location.regressionCoeff at hb
  have hC : 0 < √(2*Real.pi) := by positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hb hC)


theorem largest_label_conditioning {L d : ℕ} (M : Row L) (g : Test L)
    (hg : ShiftedTest (d := d) g) (hd : 0 < d) (hdM : d < M.card)
    (x : Fin L) (hx : x ∈ M) (hmax : ∀ i ∈ M, i ≤ x) :
    smean M d g ≤
      (smean M d (fun X => if x ∈ X then g X else 0))/((d:ℝ)/M.card) :=
  largest_label_conditioning_on M g
    (fun X _ hX x hx y _ hy hxy => hg.2 X (mem_slice.mpr hX) x hx y hy hxy) hd hdM x hx hmax


end Window.Location
