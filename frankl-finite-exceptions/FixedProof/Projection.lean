module

public import FixedProof.SliceDensity
public import FixedProof.BlindAverage

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

variable {n m : ℕ} {I H Z G : Finset (Fin n)}

/-- Full designation density. Any one position in a uniform designation
can be the prescribed slot. Marginalizing that slot gives this weight. -/
noncomputable def designationDensity (I G H : Finset (Fin n)) : ℝ :=
  labelDensity I G H.card H

/-- Averaging first over the unseen positions gives the row law. In the
application `Z` is the complement of the largest side set in the clip
(hole and nonrecipient repeat), or the smallest side set (recipient repeat). -/
theorem row_likelihood (hI : IsSide n m I) (hZ : Z ⊆ I) (hH : H ⊆ Z)
    (hH₀ : H.Nonempty) (hG : G ⊆ I) (hG₀ : G.Nonempty)
    {Φ : Equiv.Perm (Fin n) → ℝ} (blind : Blind m Z Φ) :
    avg n m (fun σ => designationDensity I G (σ • H) * Φ σ) =
      avg n m (fun σ => labelDensity I G Z.card (σ • Z) * Φ σ) := by
  have I₀ : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr (hG₀.mono hG)
  have G₀ : (0 : ℝ) < G.card := by exact_mod_cast card_pos.mpr hG₀
  have H₀ : (0 : ℝ) < H.card := by exact_mod_cast card_pos.mpr hH₀
  have Z₀ : (0 : ℝ) < Z.card := by exact_mod_cast card_pos.mpr (hH₀.mono hH)
  let w : Finset (Fin n) → ℝ := fun A => (hits G A : ℝ) /
    ((H.card : ℝ) / I.card * G.card)
  have hw (σ : Equiv.Perm (Fin n)) : designationDensity I G (σ • H) = w (σ • H) := by
    simp [designationDensity, labelDensity, w]
  simp only [hw]
  rw [avg_blind hI hZ hH w blind]
  refine avg_congr fun σ _ => congrArg (fun x : ℝ => x * Φ σ) ?_
  change LastTools.smean (σ • Z) H.card w = _
  have fit : H.card ≤ (σ • Z).card := by rw [card_smul']; exact card_le_card hH
  simp only [w, div_eq_inv_mul, LastTools.smean_mul_left]
  simp only [hits_sum]
  rw [LastTools.smean_linear fit, ← hits_sum, card_smul']
  unfold labelDensity
  field_simp [I₀.ne', G₀.ne', H₀.ne', Z₀.ne']

/-- Normalization, boundedness and the L2 estimate for the actual
marginal after averaging the designations that a row cannot see. -/
theorem row_density (hI : IsSide n m I) (hZ : Z ⊆ I) (hI₁ : 1 < I.card)
    (hZ₀ : Z.Nonempty) (hG : G ⊆ I) (hG₀ : G.Nonempty) :
    avg n m (fun σ => labelDensity I G Z.card (σ • Z)) = 1 ∧
    (∀ σ : Equiv.Perm (Fin n), 0 ≤ labelDensity I G Z.card (σ • Z) ∧
      labelDensity I G Z.card (σ • Z) ≤ (I.card : ℝ) / Z.card) ∧
    avg n m (fun σ => (labelDensity I G Z.card (σ • Z) - 1) ^ 2) ≤
      1 / ((Z.card : ℝ) / I.card * G.card) := by
  obtain ⟨mass, cap, variance⟩ :=
    slice_density hI₁ hG hG₀ (card_pos.mpr hZ₀) (card_le_card hZ)
  exact ⟨(avg_side hI hZ _).trans mass, fun σ => cap (σ • Z),
    (avg_side hI hZ _).le.trans variance⟩

end Last.Signs
