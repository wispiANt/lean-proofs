module

public import Zhao.Frame

@[expose] public section

/-! Two square estimates for the loss, one for each dimension. -/

noncomputable section
namespace Zhao
open Finset InnerProductSpace ContinuousLinearMap RCLike
open scoped MatrixOrder InnerProductSpace
set_option maxHeartbeats 1200000
variable {K : Type} [RCLike K] {n d m : ℕ}

def flat (K : Type) [RCLike K] (n : ℕ) := vec K (fun _ : Fin n => Real.sqrt (1/(n:ℝ)))

lemma flat_unit (hn : 1 ≤ n) : ‖flat K n‖ = 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : ‖flat K n‖^2 = 1 := by
    rw [flat, vec_sq]
    simp [Real.sq_sqrt, hn'.ne']
  nlinarith [norm_nonneg (flat K n)]

variable {A : Fin n → Op K d} {v : V K d}
namespace Frame
variable (f : Frame A v)

/-- Project the defect columns onto the direction of their q-weighted sum.
Taking real parts retains equality on that sum, even over ℂ. -/
lemma witness :
    ∃ (G : Op K n) (p D : Fin n → ℝ),
      (∀ x, ‖G x‖^2 = ‖x‖^2 - ‖f.W x‖^2) ∧
      (∀ i, 0 ≤ D i) ∧ (∑ i, p i ^ 2 ≤ 1) ∧
      energy G = ∑ i, p i ^ 2 + ∑ i, D i ∧
      (∑ i, p i)^2 / (n:ℝ) ≤ ‖G (flat K n)‖^2 ∧
      pair (J f.q) f.B = -pair (J f.q) (outer p) - ∑ i, f.q i ^ 2 * D i := by
  obtain ⟨G,hg⟩ := gramRoot _ f.wcon
  let y := G (vec K f.q)
  let u := ((‖y‖⁻¹ : ℝ) : K) • y
  let p := fun i => re ⟪u,G (basis K n i)⟫_K
  let D := fun i => ‖G (basis K n i)‖^2 - p i ^ 2
  have hu : ‖u‖ ≤ 1 := by
    simp only [u, norm_smul, norm_ofReal, abs_inv, abs_norm]
    rcases eq_or_ne ‖y‖ 0 with h|h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have aux (z : V K n) : (re ⟪u,z⟫_K)^2 ≤ ‖z‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg z)))) _
  have hp (r : Fin n → ℝ) : re ⟪u,G (vec K r)⟫_K = ∑ i, r i * p i := by
    simp only [vec, map_sum, map_smul, inner_sum, inner_smul_right, re_ofReal_mul, p]
  have ht : ∑ i, p i ^ 2 ≤ 1 := by
    have h := aux (G (vec K p))
    rw [hp, hg, vec_sq] at h
    simp only [← sq] at h
    nlinarith [sq_nonneg ‖f.W (vec K p)‖]
  refine ⟨G,p,D,hg, fun i => sub_nonneg.mpr (aux _), ht, ?_, ?_, ?_⟩
  · simp only [D, sum_sub_distrib, energy]; ring
  · have h := aux (G (flat K n))
    rw [flat, hp, ← mul_sum, mul_pow, Real.sq_sqrt (by positivity)] at h
    unfold flat
    convert h using 1
    ring
  · have hy : re ⟪u,y⟫_K = ‖y‖ := by
      simp only [u, inner_smul_left, conj_ofReal, re_ofReal_mul, inner_self_eq_norm_sq]
      by_cases h : y = 0
      · simp [h]
      · simp [sq, h]
    have he : pair (outer f.q) (outer p) = ‖G (vec K f.q)‖^2 := by
      change _ = ‖y‖^2
      rw [← hy]
      unfold y
      rw [hp, sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold outer; ring
    have hb (i) : f.B i i = 1 - p i ^ 2 - D i := by
      simp only [B, inner_self_eq_norm_sq, D, hg, OrthonormalBasis.norm_eq_one]
      ring
    rw [jp, jp, he, f.test, hg, vec_sq]
    simp only [hb, outer, mul_sub, mul_one, sum_sub_distrib, sq]
    ring

end Frame

/-- Sharp dimension-dependent upper bound for the loss. -/
theorem fixed_dimension (hn : 2 ≤ n) (hd : 1 ≤ d) (ha : Data A) (hv : ‖v‖ = 1) :
    loss A v ≤ endpoint (min n d) := by
  obtain ⟨f⟩ := frame_exists ha hv
  obtain ⟨_, p, D, -, hD, ht, -, -, he⟩ := f.witness
  have hx := sum_nonneg (s := univ) fun i _ => mul_nonneg (sq_nonneg (f.q i)) (hD i)
  rw [f.wloss]
  rcases le_total d n with h | h
  · rw [min_eq_right h]
    apply dim_bound _ _ p _ hd ht f.bb
    · rw [f.test]; positivity
    · linarith
  rw [min_eq_left h]
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : 2/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).2 (by linarith)
  have hr := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ 1 + ∑ i, p i ^ 2 - 2/(n:ℝ) by
      linarith [sum_nonneg (s := univ) fun i _ => sq_nonneg (p i)])
  have hz := sum_nonneg (s := univ) fun i _ => sum_nonneg (s := univ) fun j _ =>
    sq_nonneg (err f.q p i j)
  rw [expansion _ _ hn'] at hz
  linarith

end Zhao
