module

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Joined.Components

@[expose] public section

/-! Orthogonal Gaussian directions of the bisection tree (§3.2). -/

open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory

noncomputable section

namespace Diffuse

def rowVector {M : ℕ} (L : Finset (Fin M)) : Vec M :=
  WithLp.toLp 2 (fun i => if i ∈ L then (1 : ℝ) else 0)

private theorem rowVector_inner {M : ℕ} (L : Finset (Fin M)) (v : Vec M) :
    inner ℝ (rowVector L) v = ∑ k ∈ L, v k := by
  rw [PiLp.inner_apply]
  simp only [rowVector, PiLp.toLp_apply, Real.inner_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp

private theorem rowVector_self {M : ℕ} (L : Finset (Fin M)) :
    inner ℝ (rowVector L) (rowVector L) = L.card := by
  rw [rowVector_inner]
  calc
    _ = ∑ _k ∈ L, (1 : ℝ) := sum_congr rfl (fun k hk => by simp [rowVector, hk])
    _ = _ := by simp

private theorem rowVector_disjoint {M : ℕ} (L R : Finset (Fin M)) (h : Disjoint L R) :
    inner ℝ (rowVector L) (rowVector R) = 0 := by
  rw [rowVector_inner]
  exact Finset.sum_eq_zero (fun k hk => by
    have hn : k ∉ R := fun kr => Finset.disjoint_left.mp h hk kr
    simp [rowVector, hn])

def bridgeDirection {M : ℕ} (L R : Finset (Fin M)) : Vec M :=
  ((R.card : ℝ) / ((L.card : ℝ) + R.card)) • rowVector L -
    ((L.card : ℝ) / ((L.card : ℝ) + R.card)) • rowVector R

theorem bridgeDirection_inner {M : ℕ} (L R : Finset (Fin M)) (v : Vec M) :
    inner ℝ (bridgeDirection L R) v =
      (R.card : ℝ) / ((L.card : ℝ) + R.card) * (∑ k ∈ L, v k) -
        (L.card : ℝ) / ((L.card : ℝ) + R.card) * (∑ k ∈ R, v k) := by
  simp only [bridgeDirection, inner_sub_left, real_inner_smul_left, rowVector_inner]

theorem bridgeDirection_const {M : ℕ} (L R : Finset (Fin M)) (v : Vec M) (c : ℝ)
    (hv : ∀ k ∈ L ∪ R, v k = c) : inner ℝ (bridgeDirection L R) v = 0 := by
  have hL : (∑ k ∈ L, v k) = (L.card : ℝ) * c :=
    (sum_congr rfl fun k hk => hv k (mem_union_left _ hk)).trans (by simp)
  have hR : (∑ k ∈ R, v k) = (R.card : ℝ) * c :=
    (sum_congr rfl fun k hk => hv k (mem_union_right _ hk)).trans (by simp)
  rw [bridgeDirection_inner, hL, hR]
  ring

/-- The bridge directions at two nodes are orthogonal if one node has
constant value on the other node's labels. This covers both disjoint nodes
and a descendant contained in a single child of the ancestor. -/
theorem bridgeDirection_orthogonal {M : ℕ} (L R A B : Finset (Fin M))
    (hLR : Disjoint L R)
    (h : A ∪ B ⊆ L ∨ A ∪ B ⊆ R ∨ Disjoint (A ∪ B) (L ∪ R)) :
    inner ℝ (bridgeDirection A B) (bridgeDirection L R) = 0 := by
  rcases h with h | h | h
  · apply bridgeDirection_const _ _ _ ((R.card : ℝ) / ((L.card : ℝ) + R.card))
    intro k hk
    have hl := h hk
    have hr : k ∉ R := fun hh => Finset.disjoint_left.mp hLR hl hh
    simp [bridgeDirection, rowVector, hl, hr]
  · apply bridgeDirection_const _ _ _ (-(L.card : ℝ) / ((L.card : ℝ) + R.card))
    intro k hk
    have hr := h hk
    have hl : k ∉ L := fun hh => Finset.disjoint_left.mp hLR hh hr
    simp [bridgeDirection, rowVector, hl, hr, neg_div]
  · apply bridgeDirection_const _ _ _ 0
    intro k hk
    have hl : k ∉ L := fun hh => Finset.disjoint_left.mp h hk (mem_union_left _ hh)
    have hr : k ∉ R := fun hh => Finset.disjoint_left.mp h hk (mem_union_right _ hh)
    simp [bridgeDirection, rowVector, hl, hr]

theorem bridgeDirection_norm_sq {M : ℕ} (L R : Finset (Fin M)) (hd : Disjoint L R) :
    ‖bridgeDirection L R‖ ^ 2 = (L.card : ℝ) * R.card / ((L.card : ℝ) + R.card) := by
  rw [← real_inner_self_eq_norm_sq, bridgeDirection, inner_sub_left, inner_sub_right,
    inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right, rowVector_self,
    rowVector_disjoint L R hd, rowVector_disjoint R L hd.symm, mul_zero, sub_zero, zero_sub,
    sub_neg_eq_add]
  by_cases h : (L.card : ℝ) + R.card = 0
  · simp [h]
  · field_simp
    ring

/-- Unit directions give standard Gaussian projections. -/
theorem bridgeDirection_gaussian {M : ℕ} (v : Vec M) (hv : ‖v‖ = 1) :
    MeasurePreserving (fun g : Vec M => inner ℝ v g) (stdGaussian (Vec M)) (gaussianReal 0 1) := by
  let L : StrongDual ℝ (Vec M) := innerSL ℝ v
  refine ⟨L.continuous.measurable, ?_⟩
  change Measure.map L (stdGaussian (Vec M)) = _
  rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian, integral_strongDual_stdGaussian,
    innerSL_apply_norm, hv]
  simp

/-- The Gaussian projections in any finite orthogonal family are jointly
independent. They give the independent normalized split variables. -/
theorem bridgeDirection_independent {M : ℕ} {I : Type*} [Fintype I] (v : I → Vec M)
    (hv : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0) :
    iIndepFun (fun i (g : Vec M) => inner ℝ (v i) g) (stdGaussian (Vec M)) := by
  let L : Vec M →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi (fun i => innerSL ℝ (v i))
  have hG : HasGaussianLaw L (stdGaussian (Vec M)) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian (Vec M))).map L
  apply hG.iIndepFun_of_covariance_eq_zero
  intro i j hij
  change cov[fun g => inner ℝ (v i) g, fun g => inner ℝ (v j) g; stdGaussian (Vec M)] = 0
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
  exact hv i j hij

def bridgeInterval {M : ℕ} (a b : ℕ) (hb : b ≤ M) : Finset (Fin M) :=
  (Finset.Ico a b).attachFin fun _ hk => (Finset.mem_Ico.mp hk).2.trans_le hb

private theorem bridgeInterval_card {M a b : ℕ} (hb : b ≤ M) :
    (bridgeInterval a b hb).card = b - a := by simp [bridgeInterval, Nat.card_Ico]

private theorem bridgeInterval_mem {M a b : ℕ} (hb : b ≤ M) (i : Fin M) :
    i ∈ bridgeInterval a b hb ↔ a ≤ i.val ∧ i.val < b := by
  rw [bridgeInterval, Finset.mem_attachFin, Finset.mem_Ico]

/-- The bisection direction is exactly the prefix vector after subtraction
of the linear interpolation of the two endpoint prefix vectors. -/
theorem bridgeDirection_interpolate {M a m b : ℕ} (ha : a < m) (hm : m < b) (hb : b ≤ M) :
    bridgeDirection (bridgeInterval a m (hm.le.trans hb)) (bridgeInterval m b hb) =
      prefixVec M m - (((b - m : ℕ) : ℝ) / (b - a : ℕ)) • prefixVec M a -
        (((m - a : ℕ) : ℝ) / (b - a : ℕ)) • prefixVec M b := by
  have hba : 0 < (b - a : ℕ) := Nat.sub_pos_of_lt (ha.trans hm)
  have hsum : ((m - a : ℕ) : ℝ) + ((b - m : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) := by
    exact_mod_cast (show (m - a : ℕ) + (b - m) = b - a by omega)
  have ha₀ : (a : ℝ) ≤ m := by exact_mod_cast ha.le
  have hm₀ : (m : ℝ) ≤ b := by exact_mod_cast hm.le
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  ext i
  simp only [bridgeDirection, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    bridgeInterval_card, hsum, rowVector, prefixVec, bridgeInterval_mem]
  simp only [Nat.cast_sub ha.le, Nat.cast_sub hm.le, Nat.cast_sub (ha.le.trans hm.le)]
  have hba' : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ha.trans hm).ne')
  by_cases hia : i.val < a
  · have him : i.val < m := hia.trans ha
    have hib : i.val < b := him.trans hm
    simp [hia, him, hib, show ¬ a ≤ i.val from not_le.mpr hia,
      show ¬ m ≤ i.val from not_le.mpr him]
    field_simp
    ring
  · by_cases him : i.val < m
    · have hib : i.val < b := him.trans hm
      simp [hia, him, hib, le_of_not_gt hia, show ¬ m ≤ i.val from not_le.mpr him]
      field_simp
      ring
    · by_cases hib : i.val < b
      · simp [hia, him, hib, le_of_not_gt him]
        field_simp
        ring
      · simp [hia, him, hib]
        field_simp
        ring

end Diffuse
