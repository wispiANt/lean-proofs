module

public import Badea.Averaging
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

/-! Passing the finite endpoint estimate to a dense Hilbert union.
This is the last approximation in Badea's Lemma 2.3(a), in real coordinates. -/

open Filter Topology
open scoped InnerProductSpace

namespace Badea

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

private theorem test_error {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (J : F →ₗᵢ[ℝ] H) (A : F →L[ℝ] F) (Q : H →L[ℝ] H) (x y : H) (v w : F)
    (hy : ‖y‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hQ : ‖Q‖ ≤ 2) {r : ℝ} (hr : 0 ≤ r) (he : ‖Q (J v) - J (A v)‖ ≤ r * ‖v‖) :
    ⟪A v,w⟫_ℝ - ⟪Q x,y⟫_ℝ ≤ r + 2 * ‖J v - x‖ + 2 * ‖J w - y‖ := by
  have h₁ := (real_inner_le_norm (J (A v) - Q (J v)) (J w)).trans
    (mul_le_of_le_one_right (norm_nonneg _) ((J.norm_map _).le.trans hw))
  rw [inner_sub_left, J.inner_map_map, norm_sub_rev] at h₁
  have h₂ := (real_inner_le_norm (Q (J v)) (J w - y)).trans
    (mul_le_mul_of_nonneg_right ((Q.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ((J.norm_map _).le.trans hv))) (norm_nonneg _))
  rw [inner_sub_right] at h₂
  have h₃ := (real_inner_le_norm (Q (J v - x)) y).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (Q.le_opNorm _))
  rw [map_sub, inner_sub_left] at h₃
  linarith only [h₁,h₂,h₃,he,mul_le_of_le_one_right hr hv,
    mul_le_mul_of_nonneg_right hQ (norm_nonneg (J v - x)),
    mul_le_mul_of_nonneg_right hQ (norm_nonneg (J w - y))]

private theorem tail_loss (δ : ℕ → ℝ) (hδ : ∀ j, 0 ≤ δ j)
    (hbound : ∀ j, δ j ≤ (1/2 : ℝ) ^ j) (n N : ℕ) :
    (∑ j ∈ Finset.Ico (n+1) N, δ j) ≤ ∑' j, δ (j+n+1) := by
  have hs : Summable δ :=
    Summable.of_nonneg_of_le hδ hbound
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have ht : Summable (fun j => δ (j+n+1)) := by
    simp_rw [add_assoc]
    exact (summable_nat_add_iff _).mpr hs
  rw [Finset.sum_Ico_eq_sum_range]
  refine le_trans (le_of_eq ?_) (ht.sum_le_tsum (Finset.range (N - (n+1))) (fun j _ => hδ (j+n+1)))
  exact Finset.sum_congr rfl fun j _ => congrArg δ (by omega)

private theorem project_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : H →L[ℝ] F) (hp : ‖P‖ ≤ 1) (x : H) : ‖P x‖ ≤ ‖x‖ :=
  (P.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hp)

variable (s : ∀ n, EndSplit (E n) (E (n+1)))
    (J : ∀ n, E n →ₗᵢ[ℝ] H) (P : ∀ n, H →L[ℝ] E n)
    (hJ : ∀ n x, J (n+1) ((s n).incl x) = J n x)
    (hPn : ∀ n, ‖P n‖ ≤ 1)
    (hPJ : ∀ n x, P n (J n x) = x)
    (hlim : ∀ x, Tendsto (fun n => J n (P n x)) atTop (𝓝 x))

include hJ hPJ in
private theorem anchor_compat (n : ℕ) (a : E n) :
    ∀ j ≥ n, (s j).incl (P j (J n a)) = P (j+1) (J n a) := by
  have hf : ∀ j ≥ n, J j (P j (J n a)) = J n a := by
    intro j h
    induction j,h using Nat.le_induction with
    | base => rw [hPJ]
    | succ j hj ih =>
      have he := (hJ j (P j (J n a))).trans ih
      exact (congrArg (fun z => J (j+1) (P (j+1) z)) he.symm).trans
        (by rw [hPJ, he])
  intro j hj
  apply (J (j+1)).injective
  rw [hJ, hf j hj, hf (j+1) (by omega)]

include hPn hlim in
private theorem choose_anchor (x : H) (hx : ‖x‖ = 1) :
    ∀ᶠ n in atTop, 7/8 ≤ ‖P n x‖ ∧ ‖P n x‖ ≤ 1 ∧
      ∀ j, ‖P j x - P j (J n (P n x))‖ ≤ 1/8 := by
  filter_upwards [Metric.tendsto_nhds.mp (hlim x) (1/8) (by norm_num)] with n hn
  rw [dist_comm, dist_eq_norm] at hn
  have h := norm_sub_norm_le x (J n (P n x))
  rw [(J n).norm_map, hx] at h
  refine ⟨by linarith, (project_bound _ (hPn n) x).trans_eq hx, fun j => ?_⟩
  rw [← map_sub]
  exact (project_bound _ (hPn j) _).trans hn.le

variable (I : ∀ n, Set (E n →L[ℝ] E n)) (δ μ : ℕ → ℝ)
    (hδ : ∀ n, 0 ≤ δ n) (hbound : ∀ n, δ n ≤ (1/2 : ℝ) ^ n)
    (hμ : ∀ n, 0 < μ n) (htail : ∀ n, ∑' j, δ (j+n+1) ≤ μ n / 32)
    (hp : ∀ j, (s j).Places (I j) (I (j+1)) (δ j))
    (hz : ∀ j, 0 ∈ I j)
    (hr : ∀ j, ∀ a b : E j, 7/8 ≤ ‖a‖ → ‖a‖ ≤ 1 → 7/8 ≤ ‖b‖ → ‖b‖ ≤ 1 →
      ∀ v w : E (j+1), ‖v - (s j).incl a‖ ≤ 1/4 → ‖w - (s j).incl b‖ ≤ 1/4 →
      ∃ A ∈ I (j+1), μ j ≤ ⟪A v,w⟫_ℝ)
    (W : H → Submodule ℝ H)
    (hQ : ∀ n, ∀ A ∈ I n, ∃ Q : H →L[ℝ] H, ‖Q‖ ≤ 2 ∧
      (∀ x, ‖Q (J n x) - J n (A x)‖ ≤ 3 * (1/2 : ℝ) ^ n * ‖x‖) ∧
      ∀ x, Q x ∈ W x)

include hJ hPn hPJ hlim hδ hbound hμ htail hp hz hr hQ

private theorem unit_separation (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ z ∈ W x, 0 < ⟪z,y⟫_ℝ := by
  obtain ⟨n,⟨ha,ha',hax⟩,hb,hb',hby⟩ :=
    ((choose_anchor J P hPn hlim x hx).and (choose_anchor J P hPn hlim y hy)).exists
  let a := fun j => P j (J n (P n x))
  let b := fun j => P j (J n (P n y))
  have hca : ∀ j ≥ n, (s j).incl (a j) = a (j+1) :=
    anchor_compat s J P hJ hPJ n (P n x)
  have hcb : ∀ j ≥ n, (s j).incl (b j) = b (j+1) :=
    anchor_compat s J P hJ hPJ n (P n y)
  have hbase : ∀ v w : E (n+1), ‖v - a (n+1)‖ ≤ 1/4 → ‖w - b (n+1)‖ ≤ 1/4 →
      ∃ A ∈ I (n+1), μ n ≤ ⟪A v,w⟫_ℝ := by
    rw [← hca n le_rfl, ← hcb n le_rfl,
      show a n = P n x from hPJ _ _, show b n = P n y from hPJ _ _]
    exact hr n _ _ ha ha' hb hb'
  have hsmall : 0 < μ n / 32 := div_pos (hμ n) (by norm_num)
  have hd := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨N,hN,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (n+1)).and
    ((hd.eventually (gt_mem_nhds hsmall)).and
      ((Metric.tendsto_nhds.mp (hlim x) _ hsmall).and
        (Metric.tendsto_nhds.mp (hlim y) _ hsmall)))).exists
  rw [dist_eq_norm] at h₂ h₃
  obtain ⟨A,hA,hpair⟩ := averaging s I δ hδ hp a b (n := n+1)
    (fun j hj => hca j (by omega)) (fun j hj => hcb j (by omega))
    (μ n) (hμ n).le (hz _) hbase N hN (P N x) (P N y)
  obtain ⟨Q,hQn,he,hmem⟩ := hQ N A hA
  refine ⟨Q x,hmem x,?_⟩
  have hv := (project_bound _ (hPn N) x).trans_eq hx
  have hw := (project_bound _ (hPn N) y).trans_eq hy
  have herr := test_error (J N) A Q x y (P N x) (P N y)
    hy.le hv hw hQn (by positivity) (he _)
  have hs := (tail_loss δ hδ hbound n N).trans (htail n)
  have hs0 : 0 ≤ ∑ j ∈ Finset.Ico (n+1) N, δ j := Finset.sum_nonneg (fun j _ => hδ j)
  have hl := (mul_le_of_le_one_right (mul_nonneg hs0 (norm_nonneg _)) hw).trans
    ((mul_le_of_le_one_right hs0 hv).trans hs)
  have hdist : ‖P N x - a N‖ ^ 2 + ‖P N y - b N‖ ^ 2 ≤ 1/32 := by
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hax N) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hby N) 2)).trans (by norm_num)
  linarith only [hpair,herr,hl,mul_le_mul_of_nonneg_left hdist (hμ n).le,h₁,h₂,h₃,hμ n]

/-- Separation in the completion. The sets I may be arbitrary, provided each
of their tests admits a transfer into the prescribed spaces W x. -/
theorem averaging_limit (hW : ∀ (r : ℝ) (x : H), W (r • x) ≤ W x)
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) : ∃ z ∈ W x, 0 < ⟪z,y⟫_ℝ := by
  obtain ⟨z,hz,hpos⟩ := unit_separation s J P hJ hPn hPJ hlim I δ μ
    hδ hbound hμ htail hp hz hr W hQ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
    (by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])
    (by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])
  rw [real_inner_smul_right] at hpos
  exact ⟨z,hW _ _ hz,pos_of_mul_pos_right hpos (by positivity)⟩

end Badea
