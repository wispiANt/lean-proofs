module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Power estimates for fast towers, after Badea, arXiv:2612.11974v1, Lemma 2.3(b).
All convergence statements here use the operator norm for powers and pointwise
convergence for the approximants. The root criterion works over real spaces.
-/

open Filter Topology

namespace Badea

/-- A contraction with arbitrarily small power roots is quasinilpotent.
This is the norm definition, valid independently of the scalar field. -/
theorem powerRoot_zero {A : Type*} [NormedRing A] [NormOneClass A]
    (T : A) (hT : ‖T‖ ≤ 1)
    (h : ∀ r : ℝ, 0 < r → ∃ d : ℕ, 0 < d ∧ ‖T ^ d‖ ≤ r ^ d) :
    Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := min (ε / 2) 1
  have hr : 0 < r := lt_min (by positivity) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hre : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨d, hd, hdT⟩ := h (r ^ 2) (by positivity)
  filter_upwards [eventually_ge_atTop (2 * d)] with n hn
  have hn0 : n ≠ 0 := by omega
  have hrn : ‖T ^ n‖ ≤ r ^ n := by
    have hrem := Nat.mod_lt n hd
    have hdiv := Nat.mod_add_div n d
    have hbig : n ≤ 2 * (d * (n / d)) := by omega
    calc
      ‖T ^ n‖ = ‖T ^ (n % d) * (T ^ d) ^ (n / d)‖ := by
        rw [← pow_mul, ← pow_add, hdiv]
      _ ≤ ‖T ^ (n % d)‖ * ‖(T ^ d) ^ (n / d)‖ := norm_mul_le _ _
      _ ≤ 1 * ((r ^ 2) ^ d) ^ (n / d) := by
        apply mul_le_mul _ _ (norm_nonneg _) zero_le_one
        · exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hT)
        · exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hdT _)
      _ ≤ r ^ n := by
        rw [one_mul, ← pow_mul, ← pow_mul]
        exact pow_le_pow_of_le_one hr.le hr1 hbig
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hre
  calc
    _ ≤ (r ^ n) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (norm_nonneg _) hrn (by positivity)
    _ = r := by
      rw [one_div, Real.pow_rpow_inv_natCast hr.le hn0]

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strong transfer for a fixed test on an increasing dense union.
The operators already act on the common completion (extend from a
finite stage by projection). The step estimates are only required on
the current stage. Adapted from Anthropic, PBC, Minimal/Limit.lean,
`exists_limit_op` (Apache-2.0), with a general summable error budget. -/
theorem transfer_limit [CompleteSpace E]
    (K : ℕ → Set E) (hK : Monotone K) (hdense : Dense (⋃ n, K n))
    (U : ℕ → E →L[ℝ] E) (C : ℝ) (hC : 0 < C) (hu : ∀ n, ‖U n‖ ≤ C)
    (δ : ℕ → ℝ) (hδ : Summable δ)
    (hstep : ∀ n, ∀ x ∈ K n, dist (U n x) (U (n+1) x) ≤ δ n * ‖x‖) :
    ∃ T : E →L[ℝ] E, ‖T‖ ≤ C ∧ (∀ x, Tendsto (fun n => U n x) atTop (𝓝 (T x))) ∧
      ∀ n, ∀ x ∈ K n, dist (U n x) (T x) ≤ (∑' m, δ (m+n)) * ‖x‖ := by
  have hdist (n : ℕ) (x : E) (hx : x ∈ K n) (m : ℕ) :
      dist (U (m+n) x) (U (m.succ+n) x) ≤ δ (m+n) * ‖x‖ := by
    rw [Nat.succ_add]
    exact hstep _ x (hK (Nat.le_add_left n m) hx)
  have hsum (n : ℕ) (x : E) : Summable fun m => δ (m+n) * ‖x‖ :=
    ((summable_nat_add_iff n).mpr hδ).mul_right _
  have hcau (x : E) : CauchySeq (fun m => U m x) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := hdense.exists_dist_lt x (show 0 < ε / 3 / C by positivity)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    have hc : CauchySeq (fun m => U m y) := by
      rw [← cauchySeq_shift n]
      exact cauchySeq_of_dist_le_of_summable _ (hdist n y hn) (hsum n y)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hc (ε / 3) (by positivity)
    have hshort (m : ℕ) : dist (U m x) (U m y) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      rw [dist_eq_norm] at hxy
      exact (((U m).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hu m)
        (norm_nonneg _))).trans_lt ((lt_div_iff₀' hC).mp hxy)
    refine ⟨N, fun m hm => ?_⟩
    refine (dist_triangle4 _ (U m y) (U N y) _).trans_lt ?_
    rw [dist_comm (U N y)]
    linarith [hshort m, hshort N, hN m hm]
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hcau x)
  let L : E →ₗ[ℝ] E :=
    { toFun := f
      map_add' := fun x y => tendsto_nhds_unique (hf (x+y))
        (by simpa only [map_add] using (hf x).add (hf y))
      map_smul' := fun a x => tendsto_nhds_unique (hf (a • x))
        (by simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul a) }
  have hL (x : E) : ‖L x‖ ≤ C * ‖x‖ :=
    le_of_tendsto' (hf x).norm fun m =>
      ((U m).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hu m) (norm_nonneg _))
  refine ⟨L.mkContinuous C hL, L.mkContinuous_norm_le hC.le hL, hf, ?_⟩
  intro n x hx
  have ht : Tendsto (fun m => U (m+n) x) atTop (𝓝 (f x)) :=
    (hf x).comp (tendsto_add_atTop_nat n)
  change dist (U n x) (f x) ≤ _
  simpa only [zero_add, tsum_mul_right] using
    dist_le_tsum_of_dist_le_of_tendsto₀ _ (hdist n x hx) (hsum n x) ht

/-- Powers also converge strongly for a sequence of contractions. -/
theorem strong_pow (U : ℕ → E →L[ℝ] E) (T : E →L[ℝ] E)
    (hc : ∀ n, ‖U n‖ ≤ 1)
    (hs : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (T x))) (d : ℕ) (x : E) :
    Tendsto (fun n => (U n ^ d) x) atTop (𝓝 ((T ^ d) x)) := by
  induction d with
  | zero => simp only [pow_zero, one_apply_eq_self]; exact tendsto_const_nhds
  | succ d ih =>
    have ha : Tendsto (fun n => U n ((U n ^ d) x - (T ^ d) x)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n => ‖(U n ^ d) x - (T ^ d) x‖)
      · intro n
        exact ((U n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hc n))
      · exact tendsto_iff_norm_sub_tendsto_zero.mp ih
    simpa only [pow_succ', mul_apply_eq_comp, map_sub, sub_add_cancel, zero_add] using ha.add (hs ((T ^ d) x))

/-- A nilpotent initial stage and a geometric budget on each later stage
control the corresponding power of the strong limit. -/
theorem transfer_power (U : ℕ → E →L[ℝ] E) (T : E →L[ℝ] E)
    (hc : ∀ n, ‖U n‖ ≤ 1)
    (hs : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (T x))) (k d : ℕ)
    (hzero : U k ^ d = 0) (b : ℝ) (hb : 0 ≤ b)
    (hstep : ∀ n ≥ k, ‖U (n+1) ^ d‖ ≤ ‖U n ^ d‖ + (1/2 : ℝ) ^ (n+1) * b) :
    ‖T ^ d‖ ≤ b := by
  have hbound (n : ℕ) (hn : k ≤ n) :
      ‖U n ^ d‖ + (1/2 : ℝ) ^ n * b ≤ b := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [hzero, norm_zero, zero_add]
      exact mul_le_of_le_one_left hb (pow_le_one₀ (by norm_num) (by norm_num))
    | succ n hn ih =>
      have h := hstep n hn
      rw [pow_succ] at h ⊢
      linarith
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  apply le_of_tendsto (strong_pow U T hc hs d x).norm
  filter_upwards [eventually_ge_atTop k] with n hn
  exact ((U n ^ d).le_opNorm x).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (by positivity)).trans (hbound n hn)) (norm_nonneg _))

/-- The stagewise fast tolerances give root convergence without assuming
complex scalar multiplication on the completed space. -/
theorem fast_quasinilpotent [Nontrivial E]
    (U : ℕ → E →L[ℝ] E) (T : E →L[ℝ] E)
    (hc : ∀ n, ‖U n‖ ≤ 1)
    (hs : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (T x)))
    (d : ℕ → ℕ) (hd : ∀ k ≥ 1, 0 < d k)
    (hzero : ∀ k ≥ 1, U k ^ d k = 0)
    (hstep : ∀ k ≥ 1, ∀ n ≥ k, ‖U (n+1) ^ d k‖ ≤ ‖U n ^ d k‖ +
      (1/2 : ℝ) ^ (n+1) * ((1/2 : ℝ) ^ k) ^ d k) :
    Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
  apply powerRoot_zero T
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    apply le_of_tendsto' (hs x).norm
    intro n
    exact ((U n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _))
  intro r hr
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨k, hk, hkr⟩ := ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds hr))).exists
  refine ⟨d k, hd k hk, ?_⟩
  exact (transfer_power U T hc hs k (d k) (hzero k hk) _ (by positivity) (hstep k hk)).trans
    (pow_le_pow_left₀ (by positivity) hkr.le _)

/-- In the pair model of complexification, the max norm gives the same
power norms on the diagonal extension as on the real space. -/
theorem pair_power_norm (T : E →L[ℝ] E) (n : ℕ) :
    ‖T.prodMap T ^ n‖ = ‖T ^ n‖ := by
  have hpow (z : E × E) :
      (T.prodMap T ^ n) z = ((T ^ n) z.1, (T ^ n) z.2) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
      rfl
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    rw [hpow, Prod.norm_def, Prod.norm_def]
    exact max_le
      (((T ^ n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)))
      (((T ^ n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have hb := (T.prodMap T ^ n).le_opNorm (x, 0)
    simpa only [hpow, Prod.norm_def, map_zero, norm_zero, max_eq_left (norm_nonneg _)] using hb

end Operators

/-- Averaging in Lemma 2.3(a). Here `a` and `b` are the two distances
from the reference vectors in the rescaled end copies. The two sum
bounds are the conclusions of Bessel's inequality. A single affine lower
bound for the pairings bypasses explicit counting of the good copies. -/
theorem average_pairing {ι : Type*} (s : Finset ι) (a b p : ι → ℝ) (μ : ℝ)
    (hμ : 0 ≤ μ)
    (ha : ∑ i ∈ s, a i ^ 2 ≤ s.card / (64 : ℝ))
    (hb : ∑ i ∈ s, b i ^ 2 ≤ s.card / (64 : ℝ))
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hgood : ∀ i ∈ s, a i ≤ 1/4 → b i ≤ 1/4 → μ ≤ p i) :
    s.card * (μ / 2) ≤ ∑ i ∈ s, p i := by
  calc
    _ ≤ μ * (s.card - 16 * (∑ i ∈ s, a i ^ 2 + ∑ i ∈ s, b i ^ 2)) := by
      rw [show (s.card : ℝ) * (μ / 2) = μ * (s.card / 2 : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hμ
    _ = ∑ i ∈ s, μ * (1 - 16 * (a i ^ 2 + b i ^ 2)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_add_distrib]
      simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : a i ≤ 1/4 ∧ b i ≤ 1/4
      · exact (mul_le_of_le_one_right hμ (by
          nlinarith [sq_nonneg (a i), sq_nonneg (b i)])).trans (hgood i hi h.1 h.2)
      apply le_trans _ (hp i hi)
      apply mul_nonpos_of_nonneg_of_nonpos hμ
      by_cases h₁ : a i ≤ 1/4
      · have h₂ : 1/4 < b i := lt_of_not_ge fun h₂ => h ⟨h₁, h₂⟩
        nlinarith [sq_nonneg (a i), sq_nonneg (b i - 1/4)]
      · have h₂ := lt_of_not_ge h₁
        nlinarith [sq_nonneg (b i), sq_nonneg (a i - 1/4)]

end Badea
