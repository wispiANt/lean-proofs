module

public import Zhao.Attainment
public import Zhao.Optimal

@[expose] public section

/-! Matrix statements in Löwner order. -/
noncomputable section
namespace Zhao
open Finset InnerProductSpace ContinuousLinearMap RCLike
open scoped MatrixOrder InnerProductSpace
set_option maxHeartbeats 1200000
variable {K : Type} [RCLike K] {n d m : ℕ}

abbrev Mat (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K
abbrev op (K : Type) [RCLike K] (d : ℕ) :=
  Matrix.toEuclideanCLM (𝕜 := K) (n := Fin d)

def ordered (A : Fin n → Mat K d) := ∑ i, ∑ j ∈ univ.erase i, A i * A j

lemma ordered_eq (A : Fin n → Mat K d) :
    ordered A = (∑ i, A i) * (∑ i, A i) - ∑ i, A i * A i := by
  simp only [ordered, sum_erase_eq_sub (mem_univ _), sum_sub_distrib, sum_mul_sum]

variable {A : Fin n → Mat K d}

lemma data_iff :
    Data (fun i => op K d (A i)) ↔ (∀ i, 0 ≤ A i) ∧ ∑ i, A i ≤ 1 := by
  rw [← sub_nonneg, ← psd_iff]
  change _ ↔ _ ∧ (op K d (1 - ∑ i, A i)).IsPositive
  rw [map_sub, map_one, map_sum]
  constructor
  · intro h
    refine ⟨fun i => (psd_iff _).mp (h.pos i), mkpos (fun x y => ?_) (fun x => ?_)⟩
    · simp only [sub_apply, one_apply_eq_self, _root_.sum_apply, inner_sub_left,
        inner_sub_right, sum_inner, inner_sum, fun i => (h.pos i).inner_left_eq_inner_right]
    · simp only [sub_apply, one_apply_eq_self, _root_.sum_apply, inner_sub_right,
        inner_self_eq_norm_sq, inner_sum, map_sub, map_sum]
      exact sub_nonneg.mpr (h.total x)
  · rintro ⟨ha,hs⟩
    refine ⟨fun i => (psd_iff _).mpr (ha i), fun x => ?_⟩
    have h := hs.re_inner_nonneg_right x
    simp only [sub_apply, one_apply_eq_self, _root_.sum_apply, inner_sub_right,
      inner_self_eq_norm_sq, inner_sum, map_sub, map_sum] at h
    exact sub_nonneg.mp h

lemma ordered_inner (ha : ∀ i, 0 ≤ A i) (x y : V K d) :
    ⟪x,op K d (ordered A) y⟫_K =
      ⟪∑ i, op K d (A i) x, ∑ i, op K d (A i) y⟫_K -
      ∑ i, ⟪op K d (A i) x,op K d (A i) y⟫_K := by
  have h (i) : (op K d (A i)).IsPositive := (psd_iff _).mpr (ha i)
  rw [ordered_eq, map_sub, map_mul, map_sum, map_sum, sub_apply, mul_apply_eq_comp,
    _root_.sum_apply, _root_.sum_apply, _root_.sum_apply,
    inner_sub_right, inner_sum, inner_sum, sum_inner]
  simp only [map_mul, mul_apply_eq_comp, fun i => (h i).inner_left_eq_inner_right]

lemma ordered_loss (ha : ∀ i, 0 ≤ A i) (x : V K d) :
    re ⟪x,op K d (ordered A) x⟫_K = -loss (fun i => op K d (A i)) x := by
  simp only [ordered_inner ha, map_sub, map_sum, inner_self_eq_norm_sq, loss, neg_sub]

lemma loss_le (hn : 2 ≤ n) (hd : 1 ≤ d) {B : Fin n → Op K d} (hb : Data B) (x : V K d) :
    loss B x ≤ endpoint (min n d) * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx, loss]
  let y := (‖x‖ : K)⁻¹ • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm hx
  have he : (‖x‖ : K) • y = x := smul_inv_smul₀ (by simp [hx]) _
  have h : loss B x = ‖x‖^2 * loss B y := by
    conv_lhs => rw [← he]
    simp only [loss, map_smul, ← Finset.smul_sum, norm_smul, norm_ofReal, abs_norm,
      mul_pow, ← mul_sum, mul_sub]
  rw [h, mul_comm]
  exact mul_le_mul_of_nonneg_right (fixed_dimension hn hd hb hy) (sq_nonneg _)

/-- The ordered, distinct two-factor sum in the normalization S ≤ I. -/
theorem lower_bound (hn : 2 ≤ n) (hd : 1 ≤ d) (ha : ∀ i, 0 ≤ A i) (hs : ∑ i, A i ≤ 1) :
    (-endpoint (min n d)) • (1 : Mat K d) ≤ ordered A := by
  rw [← sub_nonneg, ← psd_iff]
  let c := -endpoint (min n d)
  change (op K d (ordered A - c • 1)).IsPositive
  rw [real_smul_eq_coe_smul (K := K), map_sub, map_smul, map_one]
  apply mkpos
  · intro x y
    have h : ⟪op K d (ordered A) x,y⟫_K = ⟪x,op K d (ordered A) y⟫_K := by
      rw [← inner_conj_symm, ordered_inner ha, ordered_inner ha]
      simp only [map_sub, map_sum, inner_conj_symm]
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_sub_right, h,
      inner_smul_left, inner_smul_right, conj_ofReal]
  · intro x
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, map_sub, ordered_loss ha,
      inner_smul_right, re_ofReal_mul, inner_self_eq_norm_sq]
    unfold c
    linarith only [loss_le hn hd (data_iff.mpr ⟨ha,hs⟩) x]

/-- Attainment in Löwner order, witnessed by a unit eigenvector. -/
theorem lower_attained (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ (A : Fin n → Mat K d) (v : V K d),
      (∀ i, 0 ≤ A i) ∧ ∑ i, A i ≤ 1 ∧ ‖v‖ = 1 ∧
      op K d (ordered A) v = (-endpoint (min n d) : ℝ) • v := by
  obtain ⟨B, v, hb, hv, hl⟩ := attainment (K := K) hn hd
  let A := fun i => (op K d).symm (B i)
  have h : (fun i => op K d (A i)) = B := by funext i; simp [A]
  obtain ⟨ha,hs⟩ := (data_iff (A := A)).mp (h.symm ▸ hb)
  refine ⟨A,v,ha,hs,hv,?_⟩
  have hp : (op K d (ordered A - (-endpoint (min n d)) • 1)).IsPositive :=
    (psd_iff _).mpr (sub_nonneg.mpr (lower_bound hn hd ha hs))
  rw [real_smul_eq_coe_smul (K := K), map_sub, map_smul, map_one] at hp
  obtain ⟨G, -, hg⟩ := root hp
  have hz := congrArg re (hg v v)
  rw [inner_self_eq_norm_sq, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, map_sub,
    ordered_loss ha, h, hl, inner_smul_right, re_ofReal_mul, inner_self_eq_norm_sq, hv] at hz
  have h0 : G v = 0 := norm_eq_zero.mp (by nlinarith)
  apply ext_inner_left K
  intro x
  have he := hg x v
  rw [h0, inner_zero_right, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right] at he
  rw [real_smul_eq_coe_smul (K := K)]
  exact sub_eq_zero.mp he.symm

/-- Quantitative intertwining for matrix inputs. The target space of the
operator difference is all of Kᵈ. -/
theorem matrix_reducing_block (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : ∑ i, A i ≤ 1)
    {v : V K d} (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/(8*(n:ℝ)))
    (hl : re ⟪v,op K d (ordered A) v⟫_K ≤ -endpoint n + δ^2) :
    ∃ T : V K n →ₗᵢ[K] V K d, T (flat K n) = v ∧
      ∀ i, error (op K d (A i)) (model K n (1/2) i) T ≤ 60*n*δ := by
  rw [ordered_loss ha] at hl
  exact reducing_block hn (data_iff.mpr ⟨ha,hs⟩) hv hδ hsmall (by linarith)

lemma ordered_scale (r : ℝ) (A : Fin n → Mat K d) :
    ordered (fun i => r • A i) = r^2 • ordered A := by
  simp only [ordered, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, sq]

open Matrix
open scoped ComplexOrder
lemma scale_le {X Y : Mat K d} (h : X ≤ Y) {r : ℝ} (hr : 0 ≤ r) : r • X ≤ r • Y := by
  rw [← sub_nonneg, ← smul_sub]
  exact ((sub_nonneg.mpr h).posSemidef.smul hr).nonneg

theorem scaled_lower (hn : 2 ≤ n) (hd : 1 ≤ d) (ha : ∀ i, 0 ≤ A i)
    {r : ℝ} (hr : 0 < r) (hs : ∑ i, A i ≤ r • (1 : Mat K d)) :
    (-(r^2 * endpoint (min n d))) • (1 : Mat K d) ≤ ordered A := by
  have hp (i) : 0 ≤ r⁻¹ • A i := ((ha i).posSemidef.smul (inv_pos.mpr hr).le).nonneg
  have hs' : ∑ i, r⁻¹ • A i ≤ 1 := by
    rw [← Finset.smul_sum]
    simpa [inv_smul_smul₀ hr.ne'] using scale_le hs (inv_pos.mpr hr).le
  have h := scale_le (lower_bound hn hd hp hs') (sq_nonneg r)
  rw [ordered_scale, inv_pow, smul_inv_smul₀ (by positivity), smul_smul, mul_neg] at h
  exact h

theorem zhao_lower (hn : 2 ≤ n) (hd : 1 ≤ d) (ha : ∀ i, 0 ≤ A i)
    (hs : ∑ i, A i ≤ (n:ℝ) • (1 : Mat K d)) :
    (-((n:ℝ)^2 * endpoint (min n d))) • (1 : Mat K d) ≤ ordered A :=
  scaled_lower hn hd ha (by exact_mod_cast (show 0 < n by omega)) hs

theorem average_lower (hn : 2 ≤ n) (hd : 1 ≤ d) (ha : ∀ i, 0 ≤ A i)
    (hs : ∑ i, A i ≤ (n:ℝ) • (1 : Mat K d)) :
    (-((n:ℝ)^2 * endpoint (min n d)) / (n*(n-1:ℝ))) • (1 : Mat K d) ≤
      ((n:ℝ)*(n-1:ℝ))⁻¹ • ordered A := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := scale_le (zhao_lower hn hd ha hs)
    (inv_nonneg.mpr (mul_nonneg (by linarith : 0 ≤ (n:ℝ)) (by linarith : 0 ≤ (n:ℝ)-1)))
  rwa [smul_smul, ← div_eq_inv_mul] at h

theorem gap (hd : 1 ≤ d) (h : d < n) :
    endpoint n - endpoint (min n d) = ((n:ℝ)-d)/(4*n*d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [min_eq_right h.le]
  unfold endpoint
  field_simp
  ring

theorem scaled_attained (hn : 2 ≤ n) (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∃ (A : Fin n → Mat K d) (v : V K d),
      (∀ i, 0 ≤ A i) ∧ ∑ i, A i ≤ r • (1 : Mat K d) ∧ ‖v‖ = 1 ∧
      op K d (ordered A) v = (-(r^2 * endpoint (min n d))) • v := by
  obtain ⟨A,v,ha,hs,hv,he⟩ := lower_attained (K := K) hn hd
  refine ⟨fun i => r • A i, v, fun i => ((ha i).posSemidef.smul hr.le).nonneg,
    ?_, hv, ?_⟩
  · rw [← Finset.smul_sum]; exact scale_le hs hr.le
  · rw [ordered_scale, real_smul_eq_coe_smul (K := K), map_smul, _root_.smul_apply, he,
      ← real_smul_eq_coe_smul, smul_smul, mul_neg]

/-- A counterexample at every smaller scale to any putative better exponent. -/
theorem matrix_optimal_exponent (hn : 2 ≤ n) {α C ε : ℝ} (hα : 1/2 < α)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ (A : Fin n → Mat K n) (v : V K n) (δ : ℝ),
      (∀ i, 0 ≤ A i) ∧ ∑ i, A i ≤ 1 ∧ ‖v‖ = 1 ∧ 0 < δ ∧ δ ≤ 1/(8*(n:ℝ)) ∧
      let g := endpoint n + re ⟪v,op K n (ordered A) v⟫_K
      0 < g ∧ g ≤ δ^2 ∧ g < ε ∧
      ∀ (T : V K n →ₗᵢ[K] V K n) (i : Fin n),
        C * g ^ α < error (op K n (A i)) (model K n (1/2) i) T := by
  obtain ⟨B,v,δ,hb,hv,hδ,hs,hg⟩ := optimal_exponent (K := K) hn hα hC hε
  let A := fun i => (op K n).symm (B i)
  have h : (fun i => op K n (A i)) = B := by funext i; simp [A]
  obtain ⟨ha, ht⟩ := (data_iff (A := A)).mp (h.symm ▸ hb)
  refine ⟨A,v,δ,ha,ht,hv,hδ,hs,?_⟩
  dsimp only
  rw [ordered_loss ha, h, ← sub_eq_add_neg]
  simpa only [A, StarAlgEquiv.apply_symm_apply] using hg

end Zhao
