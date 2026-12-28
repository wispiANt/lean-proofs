module

public import BoundProof.Bounded45.FiniteLaplace
public import BoundProof.Bounded45.SamplingCoefficients
public import BoundProof.Bounded45.SymmetricSampling
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-! The Laplace transform limit for weighted sampling without replacement,
using finite inclusion probabilities and Newton's identities. -/

namespace Bounded45

open Filter Finset LastStretch
open scoped Topology BigOperators

private theorem elementaryWeight_range (n k : ℕ) (z : ℕ → ℝ) :
    (∑ A ∈ (range n).powersetCard k, ∏ x ∈ A, z x) =
      elementaryWeight (fun x : Fin n => z x.val) k := by
  classical
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have he : (univ : Finset (Fin n)).map e = range n := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_map, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [← he, powersetCard_map, sum_map]
  rw [elementaryWeight]
  apply sum_congr rfl
  intro A _
  change (∏ x ∈ A.map e, z x) = _
  rw [prod_map]
  rfl

private theorem productExpansion_by_rank (n d : ℕ) (z : ℕ → ℝ) :
    avg (range n) d (fun X => ∏ x ∈ X, (1 - z x)) =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * inclusionProbability n d k *
        elementaryWeight (fun x : Fin n => z x.val) k := by
  classical
  simp_rw [sub_eq_add_neg]
  rw [uniformProduct_expansion]
  simp only [card_range]
  have hmaps : Set.MapsTo (fun A : Finset ℕ => A.card) ((range n).powerset : Set (Finset ℕ))
      ((range (n + 1)) : Set ℕ) := by
    intro A hA
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card (mem_powerset.mp hA)).trans_eq (card_range _)))
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro k _
  rw [← powersetCard_eq_filter, ← elementaryWeight_range, mul_sum]
  apply sum_congr rfl
  intro A hA
  have ha := (mem_powersetCard.mp hA).2
  rw [ha, inclusionProbability]
  split_ifs
  · have hneg : (∏ x ∈ A, -z x) = (-1 : ℝ) ^ k * ∏ x ∈ A, z x := by
      calc
        _ = ∏ x ∈ A, (-1 : ℝ) * z x := by simp only [neg_one_mul]
        _ = _ := by rw [prod_mul_distrib, prod_const, ha]
    rw [hneg]
    ring
  · simp

private theorem scaled_elementaryWeight {A : Type*} [Fintype A]
    (p : ℝ) (u : A → ℝ) (k : ℕ) :
    elementaryWeight (fun x => p * u x) k = p ^ k * elementaryWeight u k := by
  rw [elementaryWeight, elementaryWeight, mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hS).2]

private noncomputable def transformTerm (n d k : ℕ) (z : ℕ → ℝ) : ℝ :=
  (-1 : ℝ) ^ k * inclusionProbability n d k * elementaryWeight (fun x : Fin n => z x.val) k

/-- A sparse uniform sample with scaled transform deficits having total
limit `μ` has product expectation tending to `exp(-μ)`. -/
theorem weightedProduct_tendsto {ι : Type*} {l : Filter ι} {n d : ι → ℕ}
    {z : ι → ℕ → ℝ} {μ : ℝ}
    (hn : Tendsto n l atTop) (hd : Tendsto d l atTop) (hle : ∀ᶠ i in l, d i ≤ n i)
    (hp : Tendsto (fun i => (d i : ℝ) / n i) l (𝓝 0))
    (hz : ∀ᶠ i in l, ∀ x < n i, 0 ≤ z i x ∧ z i x ≤ 1)
    (hzsum : Tendsto (fun i => ((d i : ℝ) / n i) * ∑ x ∈ range (n i), z i x)
      l (𝓝 μ)) :
    Tendsto (fun i => avg (range (n i)) (d i) (fun X => ∏ x ∈ X, (1 - z i x)))
      l (𝓝 (Real.exp (-μ))) := by
  let p (i : ι) := (d i : ℝ) / n i
  let u (i : ι) (x : Fin (n i)) := p i * z i x.val
  have hp₀ (i : ι) : 0 ≤ p i := by dsimp [p]; positivity
  have hpos : ∀ᶠ i in l, 0 < p i := by
    filter_upwards [tendsto_atTop.1 hn 1, tendsto_atTop.1 hd 1] with i hni hdi
    exact div_pos (by exact_mod_cast (show 0 < d i by omega))
      (by exact_mod_cast (show 0 < n i by omega))
  have hu : ∀ᶠ i in l, ∀ x, 0 ≤ u i x ∧ u i x ≤ p i := by
    filter_upwards [hz] with i hi x
    obtain ⟨h₀, h₁⟩ := hi x x.isLt
    exact ⟨mul_nonneg (hp₀ i) h₀, mul_le_of_le_one_right (hp₀ i) h₁⟩
  have hsum : Tendsto (fun i => ∑ x, u i x) l (𝓝 μ) := by
    simpa only [u, p, ← mul_sum, Fin.sum_univ_eq_sum_range] using hzsum
  have hterms (k : ℕ) : Tendsto (fun i => transformTerm (n i) (d i) k (z i))
      l (𝓝 ((-μ) ^ k / (k.factorial : ℝ))) := by
    have h := ((scaledInclusion_tendsto hn hd hle k).mul
      (elementaryWeight_tendsto hp hu hsum k)).const_mul ((-1 : ℝ) ^ k)
    simp only [one_mul, ← mul_div_assoc, ← mul_pow, neg_one_mul] at h
    apply h.congr'
    filter_upwards [hpos] with i hi
    simp only [u, transformTerm, scaled_elementaryWeight]
    change (-1 : ℝ) ^ k * (inclusionProbability _ _ _ / p i ^ k *
      (p i ^ k * elementaryWeight _ k)) = _
    rw [← mul_assoc (inclusionProbability _ _ _ / p i ^ k),
      div_mul_cancel₀ _ (pow_ne_zero _ hi.ne'), mul_assoc]
  have hdom : ∀ᶠ i in l, ∀ k, ‖transformTerm (n i) (d i) k (z i)‖ ≤
      Real.exp (2 * (μ + 1)) * (1 / 2 : ℝ) ^ k := by
    filter_upwards [hz, hu, hle, tendsto_atTop.1 hn 1,
      hsum.eventually_le_const (lt_add_one μ)] with i hzi hui hdi hni hsi k
    have hElem : 0 ≤ elementaryWeight (fun x : Fin (n i) => z i x.val) k :=
      sum_nonneg fun _ _ => prod_nonneg fun x _ => (hzi x x.isLt).1
    have hInc := inclusionProbability_le (show 0 < n i by omega) hdi k
    rw [transformTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (inclusionProbability_nonneg _ _ _), abs_of_nonneg hElem]
    calc
      _ ≤ p i ^ k * elementaryWeight (fun x : Fin (n i) => z i x.val) k :=
        mul_le_mul_of_nonneg_right hInc hElem
      _ = elementaryWeight (u i) k := (scaled_elementaryWeight _ _ _).symm
      _ ≤ Real.exp (2 * ∑ x, u i x) * (1 / 2 : ℝ) ^ k :=
        elementaryWeight_geometric _ (fun x => (hui x).1) _
      _ ≤ _ := by gcongr
  have hsummable : Summable (fun k : ℕ => Real.exp (2 * (μ + 1)) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
  have h := tendsto_tsum_of_dominated_convergence hsummable hterms hdom
  have hExp : (∑' k : ℕ, (-μ) ^ k / (k.factorial : ℝ)) = Real.exp (-μ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (-μ)).symm
  rw [hExp] at h
  apply h.congr
  intro i
  rw [productExpansion_by_rank]
  apply tsum_eq_sum
  intro k hk
  have hkn : n i < k := by simpa only [mem_range, Nat.lt_succ_iff, not_le] using hk
  have hz : elementaryWeight (fun x : Fin (n i) => z i x.val) k = 0 := by
    have he : (univ : Finset (Fin (n i))).powersetCard k = ∅ :=
      powersetCard_eq_empty.mpr (by simpa only [card_univ, Fintype.card_fin] using hkn)
    simp only [elementaryWeight, he, sum_empty]
  simp [transformTerm, hz]

end Bounded45
