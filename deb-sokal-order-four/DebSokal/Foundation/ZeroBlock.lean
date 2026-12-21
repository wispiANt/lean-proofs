module

public import DebSokal.Foundation.Minors

/-!
# A zero block forces a zero determinant

If every entry at rows up to `p` and columns from `p` onward vanishes, every permutation
term meets the zero block. This handles a failed support inequality at any minor size.
-/

@[expose] public section

noncomputable section
namespace Triangles.Deb
open Finset

variable {n : ℕ}

theorem gap_zero (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n)
    (h : ∀ i j, i ≤ p → p ≤ j → M i j = 0) : M.det = 0 := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply sum_eq_zero
  intro σ _
  have ex : ∃ i, i ≤ p ∧ p ≤ σ i := by
    by_contra! hn
    have hc := card_le_card_of_injOn (s:=Iic p) (t:=Iio p) σ
      (fun i hi => mem_Iio.mpr (hn i (mem_Iic.mp hi))) σ.injective.injOn
    rw [Fin.card_Iic,Fin.card_Iio] at hc
    omega
  obtain ⟨i,hi,he⟩ := ex
  rw [prod_eq_zero (f:=fun k => M.transpose (σ k) k) (mem_univ i) (show M.transpose (σ i) i = 0 from h i (σ i) hi he),mul_zero]

end Triangles.Deb
