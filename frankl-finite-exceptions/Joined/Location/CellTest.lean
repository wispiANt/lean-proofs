module

public import Mathlib.GroupTheory.Perm.Fin
public import Joined.Location.EndAdmissibility
public import Joined.Location.RegressionFinite

@[expose] public section

namespace Window.Location

open Finset

/-- The permutations acting separately on the cells. -/
def cellPermutations {L : ℕ} (cell : Fin L → ℕ) : Finset (Equiv.Perm (Fin L)) :=
  univ.filter fun π => ∀ x, cell (π x) = cell x

theorem cellPermutations_nonempty {L : ℕ} (cell : Fin L → ℕ) :
    (cellPermutations cell).Nonempty := by
  exact ⟨Equiv.refl _, mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩

/-- Uniform symmetrization over the cell-preserving permutations. -/
noncomputable def cellAverageTest {L : ℕ} (cell : Fin L → ℕ) (f : Test L) : Test L :=
  fun X => (∑ π ∈ cellPermutations cell, f (X.map π.toEmbedding)) /
    ((cellPermutations cell).card:ℝ)

theorem cell_average_invariant {L : ℕ} (cell : Fin L → ℕ) (f : Test L)
    (π : Equiv.Perm (Fin L)) (hπ : π ∈ cellPermutations cell) (X : Row L) :
    cellAverageTest cell f (X.map π.toEmbedding) = cellAverageTest cell f X := by
  have hp := (mem_filter.mp hπ).2
  unfold cellAverageTest
  congr 1
  apply sum_bij (fun σ _ => π.trans σ)
  · intro σ hσ
    have hs := (mem_filter.mp hσ).2
    exact mem_filter.mpr ⟨mem_univ _,fun x => (hs (π x)).trans (hp x)⟩
  · intro σ _ τ _ h
    ext x
    simpa using congrArg (fun e : Equiv.Perm (Fin L) => (e (π.symm x)).val) h
  · intro σ hσ
    have hs := (mem_filter.mp hσ).2
    have hpinv (x : Fin L) : cell (π.symm x) = cell x := by simpa using (hp (π.symm x)).symm
    refine ⟨π.symm.trans σ,mem_filter.mpr ⟨mem_univ _,fun x => (hs (π.symm x)).trans (hpinv x)⟩,?_⟩
    ext x
    simp
  · intro σ _
    rw [map_map]
    rfl

theorem cell_average_swap {L : ℕ} (cell : Fin L → ℕ) (f : Test L)
    (x y : Fin L) (h : cell x = cell y) (X : Row L) :
    cellAverageTest cell f (X.map (Equiv.swap x y).toEmbedding) = cellAverageTest cell f X := by
  refine cell_average_invariant cell f _ (mem_filter.mpr ⟨mem_univ _,?_⟩) X
  intro u
  simp only [Equiv.swap_apply_def]
  split_ifs with hx hy
  · rw [hx,h]
  · rw [hy,h]
  · rfl

theorem cell_average_test_shifted {L d : ℕ} (cell : Fin L → ℕ) (hc : Monotone cell)
    (f : Test L) (hf : ShiftedTest (d := d) f) :
    ShiftedTest (d := d) (cellAverageTest cell f) := by
  have hn : (0:ℝ) < (cellPermutations cell).card :=
    by exact_mod_cast (cellPermutations_nonempty cell).card_pos
  have hmem (X : Row L) (hX : X ∈ slice L d) (π : Equiv.Perm (Fin L)) :
      X.map π.toEmbedding ∈ slice L d := by rw [mem_slice,card_map,mem_slice.mp hX]
  constructor
  · intro X hX
    unfold cellAverageTest
    exact ⟨div_nonneg (sum_nonneg fun π _ => (hf.1 _ (hmem X hX π)).1) hn.le,
      (div_le_one hn).2 ((sum_le_sum (fun π (_ : π ∈ cellPermutations cell) =>
        (hf.1 _ (hmem X hX π)).2)).trans_eq (by simp))⟩
  · intro X hX x hx y hy hxy
    by_cases hE : cell x = cell y
    · have he : rightShift X x y = X.map (Equiv.swap x y).toEmbedding := by
        ext u
        simp only [rightShift, mem_insert, mem_erase,
          mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
        split_ifs with hup hv
        · subst u
          simp [hy,hxy.ne]
        · subst u
          simp [hx]
        · simp [hup,hv]
      rw [he,cell_average_swap cell f x y hE]
    · have hlt := lt_of_le_of_ne (hc hxy.le) hE
      unfold cellAverageTest
      apply div_le_div_of_nonneg_right _ hn.le
      apply sum_le_sum
      intro π hπ
      have hp := (mem_filter.mp hπ).2
      have hxy' : π x < π y := by
        by_contra! h
        have hh := hc h
        rw [hp, hp] at hh
        exact (not_le_of_gt hlt) hh
      have hmx : π x ∈ X.map π.toEmbedding := mem_map.mpr ⟨x,hx,rfl⟩
      have hmy : π y ∉ X.map π.toEmbedding := by simpa using hy
      have h := hf.2 _ (hmem X hX π) _ hmx _ hmy hxy'
      simpa only [rightShift,Finset.map_insert,Finset.map_erase,Equiv.toEmbedding_apply] using h

/-- Averaging a pointwise comparison preserves it, including the order
between the deletion and the capped test. -/
theorem cell_average_test_mono {L d : ℕ} (cell : Fin L → ℕ) (f g : Test L)
    (h : ∀ X ∈ slice L d, f X ≤ g X) (X : Row L) (hX : X ∈ slice L d) :
    cellAverageTest cell f X ≤ cellAverageTest cell g X := by
  unfold cellAverageTest
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun π _ => h _ (by rw [mem_slice,card_map,mem_slice.mp hX])

theorem cell_average_support {L : ℕ} (cell : Fin L → ℕ) (f : Test L) (X : Row L)
    (h : 0 < cellAverageTest cell f X) :
    ∃ π ∈ cellPermutations cell, 0 < f (X.map π.toEmbedding) := by
  by_contra! hn
  unfold cellAverageTest at h
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sum_nonpos hn) (by positivity))) h

open LastTools

theorem cell_average_integrate {L d : ℕ} (cell : Fin L → ℕ) (f : Test L)
    (a b : Row L → ℝ)
    (ha : ∀ π ∈ cellPermutations cell, ∀ X, a (X.map π.toEmbedding) = a X) :
    smean (univ : Row L) d (fun X => a X*cellAverageTest cell f X+b X) =
      smean (univ : Row L) d (fun X => a X*f X+b X) := by
  have hn : (0:ℝ) < (cellPermutations cell).card :=
    by exact_mod_cast (cellPermutations_nonempty cell).card_pos
  rw [smean_add,smean_add]
  congr 1
  simp only [cellAverageTest, ← mul_div_assoc, mul_sum]
  rw [show (fun X => (∑ π ∈ cellPermutations cell, a X*f (X.map π.toEmbedding)) /
      ((cellPermutations cell).card:ℝ)) =
      (fun X => ((cellPermutations cell).card:ℝ)⁻¹ *
        ∑ π ∈ cellPermutations cell, a X*f (X.map π.toEmbedding)) by ext X; rw [div_eq_inv_mul]]
  rw [smean_mul_left,smean_sum]
  have h (π : Equiv.Perm (Fin L)) (hπ : π ∈ cellPermutations cell) :
      smean (univ : Row L) d (fun X => a X*f (X.map π.toEmbedding)) =
        smean (univ : Row L) d (fun X => a X*f X) := by
    have hh := _root_.Location.smean_map_permutation (univ : Row L) d π (by simp)
      (fun X => a X*f X)
    simpa only [ha π hπ] using hh
  rw [sum_congr rfl h, sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]

theorem cell_average_mean {L : ℕ} (d : ℕ) (cell : Fin L → ℕ) (f : Test L) :
    expectation (slice L d) (cellAverageTest cell f) = expectation (slice L d) f := by
  have h := @cell_average_integrate L d cell f (fun _ => 1) (fun _ => 0) (by simp)
  simpa only [one_mul,add_zero,smean_eq,expectation,slice,card_powersetCard] using h

/-- A weighted binary loss whose weight and threshold are constant under
the cell permutations has exactly the original mean after symmetrization. -/
theorem cell_average_binary_loss {L d : ℕ} (cell : Fin L → ℕ) (f : Test L)
    (hf : ∀ X ∈ slice L d, 0 ≤ f X ∧ f X ≤ 1)
    (w : Row L → ℝ) (H : Row L → Bool)
    (hw : ∀ π ∈ cellPermutations cell, ∀ X, w (X.map π.toEmbedding) = w X)
    (hH : ∀ π ∈ cellPermutations cell, ∀ X, H (X.map π.toEmbedding) = H X) :
    expectation (slice L d) (fun X =>
      w X*|cellAverageTest cell f X-(if H X then 1 else 0)|) =
    expectation (slice L d) (fun X => w X*|f X-(if H X then 1 else 0)|) := by
  let a (X : Row L) := if H X then -w X else w X
  let b (X : Row L) := if H X then w X else 0
  have h (X : Row L) (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) :
      w X*|z-(if H X then 1 else 0)| = a X*z+b X := by
    unfold a b
    split <;> simp_all [abs_of_nonneg,abs_of_nonpos] <;> ring
  have hn : (0:ℝ) < (cellPermutations cell).card :=
    by exact_mod_cast (cellPermutations_nonempty cell).card_pos
  have hh (X : Row L) (hXd : X.card = d) : 0 ≤ cellAverageTest cell f X ∧ cellAverageTest cell f X ≤ 1 := by
    have hrow (π : Equiv.Perm (Fin L)) :
        0 ≤ f (X.map π.toEmbedding) ∧ f (X.map π.toEmbedding) ≤ 1 :=
      hf _ (by rw [mem_slice,card_map,hXd])
    unfold cellAverageTest
    exact ⟨div_nonneg (sum_nonneg fun π _ => (hrow π).1) hn.le,
      (div_le_one hn).2 ((sum_le_sum (fun π (_ : π ∈ cellPermutations cell) =>
        (hrow π).2)).trans_eq (by simp))⟩
  simp only [expectation,slice,card_powersetCard,← smean_eq]
  rw [smean_congr (fun X _ hXd => h X _ (hh X hXd)),
    smean_congr (fun X _ hXd => h X _ (hf X (mem_slice.mpr hXd)))]
  exact cell_average_integrate cell f a b (fun π hπ X => by simp only [a,hH π hπ,hw π hπ])

end Window.Location
