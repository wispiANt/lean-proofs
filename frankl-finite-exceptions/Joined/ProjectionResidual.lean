module

public import Joined.HighDegrees
public import Joined.LinearPart

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowSlices

set_option maxHeartbeats 500000

variable {α : Type*} [DecidableEq α]

/-- Remainder after deleting the constant and linear projections. -/
noncomputable def projectionResidual (I : Finset α) (k : ℕ) (f : Finset α → ℝ)
    (X : Finset α) : ℝ :=
  f X - smean I k f - ∑ i ∈ X, bitCoeff I k f i

private theorem coeff_centred {I : Finset α} {k : ℕ} (hk : 0 < k) (hIk : k < I.card)
    (f : Finset α → ℝ) : ∑ i ∈ I, bitCoeff I k f i = 0 := by
  simp only [bitCoeff, ← mul_sum, bit_difference_centred hk hIk f, mul_zero]

private theorem coeff_score_mean {I : Finset α} {k : ℕ} (hk : 0 < k) (hIk : k < I.card)
    (f : Finset α → ℝ) : smean I k (fun X => ∑ i ∈ X, bitCoeff I k f i) = 0 := by
  rw [smean_linear hIk.le, coeff_centred hk hIk f, mul_zero]

theorem residual_mean_zero {I : Finset α} {k : ℕ} (hk : 0 < k) (hIk : k < I.card)
    (f : Finset α → ℝ) : smean I k (projectionResidual I k f) = 0 := by
  unfold projectionResidual
  rw [smean_sub, smean_sub, smean_const hIk.le, coeff_score_mean hk hIk f, sub_self, sub_zero]

private theorem residual_centred_pairing {I : Finset α} {k : ℕ} (hk : 0 < k) (hIk : k < I.card)
    (f : Finset α → ℝ) {w : α → ℝ} (hw : ∑ i ∈ I, w i = 0) :
    smean I k (fun X => projectionResidual I k f X * ∑ i ∈ X, w i) = 0 := by
  simp only [projectionResidual, sub_mul, smean_sub, smean_mul_left,
    bit_projection_orthogonal hk hIk f hw, smean_linear hIk.le w, hw, mul_zero, sub_zero, sub_self]

private theorem residual_pairing {I : Finset α} {k : ℕ} (hk : 0 < k) (hIk : k < I.card)
    (f : Finset α → ℝ) (w : α → ℝ) :
    smean I k (fun X => projectionResidual I k f X * ∑ i ∈ X, w i) = 0 := by
  let μ := (∑ i ∈ I, w i) / I.card
  let c (i : α) := w i - μ
  have hI : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  have hc : ∑ i ∈ I, c i = 0 := by
    simp only [c, sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold μ
    field_simp
    ring
  have hpoint (X : Finset α) (_ : X ⊆ I) (hX : X.card = k) :
      (∑ i ∈ X, w i) = (∑ i ∈ X, c i) + (k : ℝ) * μ := by
    simp only [c, sum_sub_distrib, sum_const, nsmul_eq_mul, hX, sub_add_cancel]
  have he := smean_congr (M := I) (k := k) fun X hX hcard =>
    congrArg (fun t : ℝ => projectionResidual I k f X * t) (hpoint X hX hcard)
  rw [he]
  simp only [mul_add, smean_add, residual_centred_pairing hk hIk f hc, zero_add]
  rw [smean_congr (M := I) (k := k) (fun X _ _ =>
    mul_comm (projectionResidual I k f X) ((k : ℝ) * μ)),
    smean_mul_left, residual_mean_zero hk hIk f, mul_zero]

/-- The remainder is orthogonal to all degrees below two. -/
theorem residual_orthogonal {I : Finset α} {k : ℕ} (hk : 0 < k) (hIk : k < I.card)
    (f : Finset α → ℝ) :
    res I k (projectionResidual I k f) ∈ (V I k 2)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).2
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨J, hJ, rfl⟩ := hz
    have hJi : J.card < 2 := hJ.2
    rw [inner_res]
    have h : smean I k (fun X => sub J X * projectionResidual I k f X) = 0 := by
      by_cases hJ0 : J.card = 0
      · have hJe := card_eq_zero.mp hJ0
        simpa [hJe, sub] using residual_mean_zero hk hIk f
      · obtain ⟨a,rfl⟩ := card_eq_one.mp (show J.card = 1 by omega)
        rw [← residual_pairing hk hIk f (fun z => if z = a then (1 : ℝ) else 0)]
        apply smean_congr
        intro X _ _
        simp only [sum_ite_eq', sub, singleton_subset_iff, mul_comm]
    rw [smean_eq] at h
    exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast (Nat.choose_pos hIk.le).ne')
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
  | smul c x _ hx => simp [inner_smul_left, hx]

/-- The mean square of the remainder is at most the original second moment. -/
theorem residual_ms_le {I : Finset α} {k : ℕ} (hk : 0 < k) (hIk : k < I.card)
    (f : Finset α → ℝ) :
    ms I k (projectionResidual I k f) ≤ smean I k (fun X => f X ^ 2) := by
  let μ := smean I k f
  let c := bitCoeff I k f
  let z (X : Finset α) := ∑ i ∈ X, c i
  have hc := coeff_centred hk hIk f
  have hz := coeff_score_mean hk hIk f
  have hpair : smean I k (fun X => f X * z X) = smean I k (fun X => z X ^ 2) := by
    simpa only [sq] using bit_projection_orthogonal hk hIk f hc
  let S := smean I k (fun X => f X ^ 2)
  let T := smean I k (fun X => z X ^ 2)
  have hpoint (X : Finset α) : projectionResidual I k f X ^ 2 =
      f X ^ 2 + μ ^ 2 + z X ^ 2 - 2 * (μ * f X + f X * z X - μ * z X) := by
    change (f X - μ - z X) ^ 2 = _
    ring
  have hid : smean I k (fun X => projectionResidual I k f X ^ 2) = S - (μ ^ 2 + T) := by
    rw [smean_congr (fun X _ _ => hpoint X)]
    rw [smean_sub, smean_add, smean_add, smean_const hIk.le, smean_mul_left,
      smean_sub, smean_add, smean_mul_left, hpair, smean_mul_left]
    have hz' : smean I k z = 0 := hz
    rw [hz']
    change S + μ ^ 2 + T - 2 * (μ * μ + T - μ * 0) = S - (μ ^ 2 + T)
    ring
  have ht : 0 ≤ T := smean_nonneg fun _ _ _ => sq_nonneg _
  change smean I k (fun X => projectionResidual I k f X ^ 2) ≤ S
  rw [hid]
  exact sub_le_self _ (add_nonneg (sq_nonneg μ) ht)

end WindowSlices
