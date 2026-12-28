module

public import StarProof.LastStretch.State

@[expose] public section

open Finset
namespace StarProofLastStretch
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {u l a v w : ℕ} {F : Finset ℕ → ℝ} {i : ι}

/-- standing assumptions on the ground set -/
structure Gr (V : Finset ℕ) (l u v w : ℕ) : Prop extends Two V v w where
  hu : 1 ≤ u
  hl : 3 ≤ l
  hV : V.card = l * u

namespace Gr
variable (h : Gr V l u v w)
include h

theorem card1 : (V.erase v).card + 1 = V.card := card_erase_add_one h.v_mem
theorem big : 3 * u ≤ V.card := by rw [h.hV]; exact Nat.mul_le_mul_right _ h.hl
theorem cR : (V.card : ℝ) = l * u := by rw [h.hV]; push_cast; ring
theorem c1 : ((V.erase v).card : ℝ) = l * u - 1 := by rw [← h.cR, ← h.card1]; push_cast; ring
theorem uR : (1:ℝ) ≤ u := by exact_mod_cast h.hu
theorem lR : (3:ℝ) ≤ l := by exact_mod_cast h.hl
theorem u1 : ((u - 1 : ℕ) : ℝ) = u - 1 := by rw [Nat.cast_sub h.hu]; simp

theorem sd (P : Finset ℕ) : V \ insert v P = V.erase v \ P := by
  rw [sdiff_insert, erase_sdiff_comm]

/-- mean after a removal through `v` -/
theorem dev1 (bounds : UnitBounds F) :
    ((l:ℝ)-1)^2 * avg (V.erase v) (u-1) (fun P => (avg (V \ insert v P) u F - avg (V.erase v) u F)^2) ≤
      avg (V.erase v) u F - avg (V.erase v) u F ^ 2 := by
  have h1 := h.big; have h2 := h.hu; have h3 := h.card1
  simp only [h.sd]
  refine dev (by omega) (by omega) ?_ bounds
  rw [h.c1, h.u1]
  have := h.uR; have := h.lR
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ l - 1) (by linarith : (0:ℝ) ≤ u),
    mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ l - 1) (by linarith : (0:ℝ) ≤ u)) (by linarith : (0:ℝ) ≤ l - 2)]

theorem ld_eq : ld V u F = avg (V.erase v) (u-1) (fun A => F (insert v A)) := by
  unfold ld; rw [h.v_top]

/-- sets through `v`, and sets avoiding `v` -/
theorem split_v (F : Finset ℕ → ℝ) : avg V u F = 1 / l * avg (V.erase v) (u-1) (fun A => F (insert v A)) +
    (1 - 1 / l) * avg (V.erase v) u F := by
  have h1 := h.big; have h2 := h.hu
  have := avg_split h.v_mem (a := u-1) (by omega) F
  rw [show u - 1 + 1 = u by omega, h.cR, h.u1] at this
  rw [this]
  have hu := h.uR; have hl := h.lR
  have e : ((u:ℝ) - 1 + 1) / (l * u) = 1 / l := by field_simp; ring
  rw [e]

theorem mean_v (hF : Inc V F) : avg (V.erase v) u F ≤ ld V u F := by
  have h1 := h.big; have h2 := h.hu; have h3 := h.card1
  have := inc_last (V := V.erase v) (m := v) (a := u-1) (fun x hx => h.v_top ▸ lt_top (h.v_top.symm ▸ hx))
    (notMem_erase _ _) (by rwa [insert_erase h.v_mem]) (by omega)
  rw [show u - 1 + 1 = u by omega] at this
  rwa [h.ld_eq]

/-- the mean without `v` -/
theorem mean_without (F : Finset ℕ → ℝ) :
    avg (V.erase v) u F = avg V u F - (ld V u F - avg V u F) / (l - 1) := by
  have h1 := h.split_v F
  rw [← h.ld_eq] at h1
  have hl := h.lR
  have : (l:ℝ) - 1 ≠ 0 := by linarith
  have : (l:ℝ) ≠ 0 := by linarith
  field_simp at h1 ⊢
  linarith

end Gr

/-! ### averages over the index set -/
noncomputable def mn (D : ι → Finset ℕ → Prop) (I : Finset ι) (A : Finset ℕ) : ℝ :=
  (∑ j ∈ I, ms D j A) / I.card

theorem mn_nonneg (A : Finset ℕ) : 0 ≤ mn D I A :=
  div_nonneg (sum_nonneg fun _ _ => ms_nonneg _ _) (Nat.cast_nonneg _)
theorem mn_le (A : Finset ℕ) : mn D I A ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (sum_le_sum fun j _ => ms_le j A).trans ?_
  simp

theorem mn_bounds : UnitBounds (mn D I) := ⟨mn_nonneg, mn_le⟩

theorem mn_inc (h : ∀ i ∈ I, Inc V (ms D i)) : Inc V (mn D I) := fun A hA x hx y hy hyA hxy =>
  div_le_div_of_nonneg_right (sum_le_sum fun i hi => h i hi A hA x hx y hy hyA hxy) (Nat.cast_nonneg _)

theorem avg_mn : avg V a (mn D I) = (∑ j ∈ I, avg V a (ms D j)) / I.card := by
  unfold mn
  rw [← avg_sum]
  simp only [div_eq_mul_inv]
  exact avg_mul_right _

theorem ld_mn : ld V u (mn D I) = (∑ j ∈ I, ld V u (ms D j)) / I.card := by
  unfold mn ld
  rw [← avg_sum]
  simp only [div_eq_mul_inv]
  exact avg_mul_right _

theorem card_erase_R (hi : i ∈ I) : ((I.erase i).card : ℝ) = I.card - 1 := by
  rw [← card_erase_add_one hi]; push_cast; ring

/-- omitting one index -/
theorem mean_omit (hi : i ∈ I) (hI : 2 ≤ I.card) (x : ι → ℝ) :
    (∑ j ∈ I.erase i, x j) / (I.erase i).card = (∑ j ∈ I, x j) / I.card -
      (x i - (∑ j ∈ I, x j) / I.card) / (I.card - 1) := by
  have h2 : (2:ℝ) ≤ I.card := by exact_mod_cast hI
  rw [card_erase_R hi, ← add_sum_erase _ x hi]
  have : (I.card:ℝ) - 1 ≠ 0 := by linarith
  have : (I.card:ℝ) ≠ 0 := by linarith
  field_simp; ring

/-- total excess above the barrier -/
noncomputable def Gam (D : ι → Finset ℕ → Prop) (I : Finset ι) (V : Finset ℕ) (u : ℕ) (τ : ℝ) : ℝ :=
  ∑ j ∈ I, max (avg V u (ms D j) - τ) 0 ^ 2

theorem Gam_nonneg {τ : ℝ} : 0 ≤ Gam D I V u τ := sum_nonneg fun _ _ => sq_nonneg _

theorem mean_nonneg (i : ι) : 0 ≤ avg V u (ms D i) := avg_nonneg fun A _ _ => ms_nonneg i A

end StarProofLastStretch
