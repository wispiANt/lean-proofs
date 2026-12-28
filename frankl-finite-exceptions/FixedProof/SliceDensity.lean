module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Slice
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import Joined.LastTools.Moments

@[expose] public section

open Finset

namespace Last.Signs

/-- The number of labels in `G` that can occupy the prescribed position. -/
def hits {α : Type*} [DecidableEq α] (G A : Finset α) : ℕ := (G ∩ A).card

/-- Likelihood ratio when a uniform position in the eligible set is
conditioned to receive a label in `G`. -/
noncomputable def labelDensity {α : Type*} [DecidableEq α]
    (I G : Finset α) (k : ℕ) (A : Finset α) : ℝ :=
  (hits G A : ℝ) / ((k : ℝ) / I.card * G.card)

variable {α : Type*} [DecidableEq α] {I G : Finset α} {k : ℕ}

theorem hits_sum (G A : Finset α) :
    (hits G A : ℝ) = ∑ x ∈ A, if x ∈ G then 1 else 0 := by
  rw [← sum_filter]
  have h : A.filter (· ∈ G) = G ∩ A := by ext x; simp [and_comm]
  rw [h, sum_const, nsmul_eq_mul, mul_one]
  rfl

theorem mean_hits (hG : G ⊆ I) (hk : k ≤ I.card) :
    LastTools.smean I k (fun A => (hits G A : ℝ)) = k / (I.card : ℝ) * G.card := by
  simp only [hits_sum]
  rw [LastTools.smean_linear hk, ← hits_sum, hits, inter_eq_left.mpr hG]

/-- The squared L2 distance of the row density from one is at most
`1 / (q * |G|)`, where `q` is the fraction of eligible positions. -/
theorem slice_density (hI : 1 < I.card) (hG : G ⊆ I) (hG₀ : G.Nonempty)
    (hk₀ : 0 < k) (hk : k ≤ I.card) :
    LastTools.smean I k (labelDensity I G k) = 1 ∧
    (∀ A, 0 ≤ labelDensity I G k A ∧ labelDensity I G k A ≤ (I.card : ℝ) / k) ∧
    LastTools.smean I k (fun A => (labelDensity I G k A - 1) ^ 2) ≤
      1 / ((k : ℝ) / I.card * G.card) := by
  let p := (G.card : ℝ) / I.card
  let q := (k : ℝ) / I.card
  let μ := q * G.card
  let c : α → ℝ := fun x => (if x ∈ G then 1 else 0) - p
  have I₁ : (1 : ℝ) < I.card := by exact_mod_cast hI
  have I₀ : (0 : ℝ) < I.card := by linarith
  have G₀ : (0 : ℝ) < G.card := by exact_mod_cast card_pos.mpr hG₀
  have k₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
  have k₀ : (0 : ℝ) < k := by exact_mod_cast hk₀
  have kI : (k : ℝ) ≤ I.card := by exact_mod_cast hk
  have μ₀ : 0 < μ := by unfold μ q; positivity
  have centre : ∑ x ∈ I, c x = 0 := by
    simp only [c, sum_sub_distrib, ← hits_sum, hits, inter_eq_left.mpr hG,
      sum_const, nsmul_eq_mul, p]
    field_simp
    ring
  have diag (x : α) : c x ^ 2 =
      (if x ∈ G then (1 : ℝ) else 0) * (1 - 2 * p) + p ^ 2 := by
    unfold c
    split_ifs <;> ring
  have energy : (∑ x ∈ I, c x ^ 2) ≤ G.card := by
    simp only [diag, sum_add_distrib, ← sum_mul, ← hits_sum, hits, inter_eq_left.mpr hG,
      sum_const, nsmul_eq_mul]
    have prod : (I.card : ℝ) * p = G.card := by dsimp [p]; field_simp
    rw [show (I.card : ℝ) * p ^ 2 = G.card * p by linear_combination p * prod]
    have p₀ : 0 ≤ p := by dsimp [p]; positivity
    nlinarith only [mul_nonneg G₀.le p₀]
  have dens (A : Finset α) : labelDensity I G k A = (hits G A : ℝ) / μ := rfl
  have cap (A : Finset α) : (hits G A : ℝ) ≤ G.card := by
    exact_mod_cast card_le_card (inter_subset_left (s₁ := G) (s₂ := A))
  have stat {A : Finset α} (hA : A.card = k) :
      (labelDensity I G k A - 1) ^ 2 = (μ ^ 2)⁻¹ * (∑ x ∈ A, c x) ^ 2 := by
    rw [dens]
    simp only [c, sum_sub_distrib, ← hits_sum, sum_const, nsmul_eq_mul, hA]
    have hμ : (k : ℝ) * p = μ := by unfold p μ q; ring
    rw [hμ]
    field_simp [μ₀.ne']
  have f : (k : ℝ) * (I.card - k) / (I.card * (I.card - 1)) ≤ q := by
    rw [show (k : ℝ) * (I.card - k) / (I.card * (I.card - 1)) =
        q * ((I.card - k) / (I.card - 1)) by
          unfold q
          field_simp [I₀.ne', sub_ne_zero.mpr I₁.ne'] ]
    have h := (div_le_one (sub_pos.mpr I₁)).mpr (show (I.card : ℝ) - k ≤ I.card - 1 by linarith)
    exact mul_le_of_le_one_right (by unfold q; positivity) h
  refine ⟨?_, fun A => ⟨?_, ?_⟩, ?_⟩
  · change LastTools.smean I k (fun A => labelDensity I G k A) = 1
    simp_rw [dens, div_eq_inv_mul, LastTools.smean_mul_left]
    rw [mean_hits hG hk, show (k : ℝ) / I.card * G.card = μ from rfl]
    exact inv_mul_cancel₀ μ₀.ne'
  · rw [dens]; positivity
  · rw [dens]
    calc
      _ ≤ (G.card : ℝ) / μ := div_le_div_of_nonneg_right (cap A) μ₀.le
      _ = _ := by dsimp [μ, q]; field_simp [I₀.ne', G₀.ne', k₀.ne']
  · have eq := LastTools.smean_congr (M := I) (k := k) (fun _ _ hA => stat hA)
    rw [eq, LastTools.smean_mul_left, LastTools.smean_sq hk centre]
    have variance :
        (k : ℝ) * (I.card - k) / (I.card * (I.card - 1)) * (∑ x ∈ I, c x ^ 2) ≤ μ :=
      mul_le_mul f energy (sum_nonneg fun _ _ => sq_nonneg _) (by unfold q; positivity)
    calc
      _ ≤ (μ ^ 2)⁻¹ * μ :=
        mul_le_mul_of_nonneg_left variance (by positivity)
      _ = _ := by change _ = 1 / μ; field_simp

end Last.Signs
