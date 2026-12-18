module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Positive operators on Euclidean space and their rank-one minorants. -/

noncomputable section
namespace Zhao
open Finset InnerProductSpace ContinuousLinearMap RCLike
open scoped MatrixOrder InnerProductSpace
set_option maxHeartbeats 1200000
variable {K : Type} [RCLike K] {n d m : ℕ}

abbrev V (K : Type) [RCLike K] (d : ℕ) := EuclideanSpace K (Fin d)
abbrev Op (K : Type) [RCLike K] (d : ℕ) := V K d →L[K] V K d
abbrev basis (K : Type) [RCLike K] (d : ℕ) := EuclideanSpace.basisFun (Fin d) K

def error (A : Op K d) (B : Op K n) (T : V K n →ₗᵢ[K] V K d) :=
  ‖A.comp T.toContinuousLinearMap - T.toContinuousLinearMap.comp B‖

def proj (v : V K d) := rankOne K v v

lemma form (a x : V K d) : re ⟪x, proj a x⟫_K = ‖⟪a,x⟫_K‖^2 := by
  rw [proj, rankOne_apply, inner_smul_right, ← inner_conj_symm x a, RCLike.mul_conj,
    ← ofReal_pow, ofReal_re]

lemma psd_iff (A : Matrix (Fin d) (Fin d) K) :
    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := K)) A).IsPositive ↔ 0 ≤ A := by
  rw [← isPositive_toLinearMap_iff, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.isPositive_toEuclideanLin_iff, Matrix.nonneg_iff_posSemidef]

lemma root {A : Op K d} (h : A.IsPositive) :
    ∃ G : Op K d, G.IsPositive ∧ ∀ x y, ⟪G x,G y⟫_K = ⟪x,A y⟫_K := by
  let M := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := K)).symm A
  have hm : 0 ≤ M := (psd_iff M).mp (by simpa [M])
  let G := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := K)) (CFC.sqrt M)
  have hg : G.IsPositive := (psd_iff _).mpr (CFC.sqrt_nonneg M)
  have hgg : G * G = A := by
    unfold G
    rw [← map_mul, CFC.sqrt_mul_sqrt_self M hm, StarAlgEquiv.apply_symm_apply]
  refine ⟨G, hg, fun x y => ?_⟩
  rw [hg.inner_left_eq_inner_right]
  change ⟪x, (G * G) y⟫_K = _
  rw [hgg]

lemma mkpos {A : Op K d} (hs : ∀ x y, ⟪A x,y⟫_K = ⟪x,A y⟫_K)
    (hp : ∀ x, 0 ≤ re ⟪x,A x⟫_K) : A.IsPositive := by
  exact ⟨hs, fun x => by change 0 ≤ re ⟪A x,x⟫_K; rw [hs]; apply hp⟩

lemma psd_norm {A : Op K d} (ha : A.IsPositive)
    (hb : ∀ y, re ⟪y,A y⟫_K ≤ ‖y‖^2) (x : V K d) :
    ‖A x‖^2 ≤ re ⟪x,A x⟫_K := by
  obtain ⟨G, -, hg⟩ := root ha
  have h (y) : ‖G y‖^2 ≤ ‖y‖^2 := by rw [← inner_self_eq_norm_sq (𝕜 := K), hg]; apply hb
  have hx := norm_inner_le_norm (𝕜 := K) (G (A x)) (G x)
  rw [hg, inner_self_eq_norm_sq_to_K, norm_pow, norm_ofReal, abs_norm] at hx
  rw [← hg, inner_self_eq_norm_sq]
  nlinarith [show ‖G (A x)‖ ≤ ‖A x‖ by nlinarith [h (A x), norm_nonneg (A x)],
    mul_le_mul_of_nonneg_right (show ‖G (A x)‖ ≤ ‖A x‖ by
      nlinarith [h (A x), norm_nonneg (A x)]) (norm_nonneg (G x)), sq_nonneg (‖G x‖ - ‖A x‖)]

structure Data (A : Fin n → Op K d) : Prop where
  pos : ∀ i, (A i).IsPositive
  total : ∀ x, ∑ i, re ⟪x,A i x⟫_K ≤ ‖x‖^2

def loss (A : Fin n → Op K d) (v : V K d) :=
  ∑ i, ‖A i v‖^2 - ‖∑ i, A i v‖^2

/-- A rank-one minorant with exact action on v, including the zero case. -/
lemma column {A : Op K d} (ha : A.IsPositive) (v : V K d) :
    ∃ (q : ℝ) (a : V K d), 0 ≤ q ∧ ⟪a,v⟫_K = (q:K) ∧ A v = (q:K) • a ∧
      ∀ x, ‖⟪a,x⟫_K‖^2 ≤ re ⟪x,A x⟫_K := by
  obtain ⟨G, hg, he⟩ := root ha
  have hv : A v = G (G v) := by
    apply ext_inner_left K
    intro x
    rw [← hg.inner_left_eq_inner_right, he]
  let u := ((‖G v‖⁻¹ : ℝ) : K) • G v
  have hu : ‖u‖ ≤ 1 := by
    simp only [u, norm_smul, norm_ofReal, abs_inv, abs_norm]
    rcases eq_or_ne ‖G v‖ 0 with h|h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  refine ⟨‖G v‖, G u, norm_nonneg _, ?_, ?_, fun x => ?_⟩
  · rw [hg.inner_left_eq_inner_right]
    simp only [u, inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, conj_ofReal]
    by_cases h : G v = 0
    · simp [h]
    · simp [sq, h]
  · rw [hv, ← map_smul]
    by_cases h : G v = 0
    · simp [u, h]
    · simp [u, smul_smul, h]
  · rw [hg.inner_left_eq_inner_right, ← he, inner_self_eq_norm_sq]
    have hh := (norm_inner_le_norm (𝕜 := K) u (G x)).trans (by
      simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg (G x)) : _ ≤ ‖G x‖)
    exact pow_le_pow_left₀ (norm_nonneg _) hh _

def perp (v : V K d) : Op K d := 1 - proj v

lemma perp_apply (v x : V K d) : perp v x = x - ⟪v,x⟫_K • v := by
  simp [perp, proj, rankOne_apply]

lemma perp_sym (v x y : V K d) : ⟪perp v x,y⟫_K = ⟪x,perp v y⟫_K := by
  simp only [perp_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_conj_symm, mul_comm]

lemma perp_orth {v : V K d} (hv : ‖v‖ = 1) (x : V K d) : ⟪v,perp v x⟫_K = 0 := by
  simp [perp_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]

lemma perp_sq {v : V K d} (hv : ‖v‖ = 1) (x : V K d) :
    ‖perp v x‖^2 = ‖x‖^2 - ‖⟪v,x⟫_K‖^2 := by
  rw [perp_apply, norm_sub_sq (𝕜 := K), norm_smul, hv, mul_one]
  have h := form v x
  rw [proj, rankOne_apply] at h
  linarith

lemma perp_le {v : V K d} (hv : ‖v‖ = 1) (x : V K d) : ‖perp v x‖ ≤ ‖x‖ := by
  nlinarith [perp_sq hv x, sq_nonneg ‖⟪v,x⟫_K‖, norm_nonneg x]

lemma unit_ip {v : V K d} (hv : ‖v‖ = 1) : ⟪v,v⟫_K = 1 := by
  simp [inner_self_eq_norm_sq_to_K, hv]

lemma norm_from_sq {a b : ℝ} (h : a^2 ≤ b^2) (hb : 0 ≤ b) : a ≤ b := by nlinarith

lemma gramRoot (W : V K n →L[K] V K d) (hw : ∀ x, ‖W x‖ ≤ ‖x‖) :
    ∃ G : Op K n, ∀ x, ‖G x‖^2 = ‖x‖^2 - ‖W x‖^2 := by
  let H := (1 : Op K n) - (adjoint W).comp W
  have e (x y) : ⟪x,H y⟫_K = ⟪x,y⟫_K - ⟪W x,W y⟫_K := by
    simp [H, inner_sub_right, adjoint_inner_right]
  have hh : H.IsPositive := by
    apply mkpos
    · intro x y
      rw [e]
      simp [H, inner_sub_left, adjoint_inner_left]
    · intro x
      rw [e, map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
      nlinarith [hw x, norm_nonneg (W x)]
  obtain ⟨G, -, hg⟩ := root hh
  refine ⟨G, fun x => ?_⟩
  rw [← inner_self_eq_norm_sq (𝕜 := K), hg, e, map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

end Zhao
