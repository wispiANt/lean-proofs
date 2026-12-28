module

public import FixedProof.Compose.TrueScores
public import FixedProof.Compose.TiltMean
public import FixedProof.Compose.L58a

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

variable {n m d K L r t u : ℕ}

/-- The finite score and likelihood-ratio errors in Lemma 58(b). -/
theorem lemma58b_estimate (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L)
    {φ c : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β)
    (h2t : 2 ≤ t) (hc : Centred m c) {rep : Finset ℕ}
    (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    (p : ℝ → ℝ) {C M G J E q δ : ℝ} (hC : 0 ≤ C)
    (hp : ∀ x y, |p x - p y| ≤ C * |x - y| * (|x - y| + 2 * |y|))
    (q1 : |((t - 1 : ℕ) : ℝ) / m - q| ≤ δ)
    (q2 : |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - q| ≤ δ)
    (hE : avg n m (fun σ =>
      ((f.cut σ : ℝ) * p (lin c (chain m d σ K) / √m) -
        p 0 * lin c (chain m d σ K)) ^ 2) ≤ E)
    (hT : ∀ i < r, dmean n m t u (tilt n m t u φ)
        (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 2) ≤ M)
    (hY : ∀ i < r, dmean n m t u (tilt n m t u φ)
        (fun σ => (lin c (σ • rowPos n m d (repN t u rep i) K) / √m) ^ 4) ≤ J)
    (hG : ∀ i < r, dmean n m t u (tilt n m t u φ) (fun σ =>
        (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
            (σ • rowPos n m d (repN t u rep i) K) -
          lin c (σ • rowPos n m d (repN t u rep i) K) / √m) ^ 4) ≤ G) :
    |(∑ i ∈ range r, dmean n m t u (tilt n m t u φ) (fun σ =>
      (f.rowCut (repN t u rep i) σ : ℝ) *
        p (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
          (σ • rowPos n m d (repN t u rep i) K)))) -
      r * avg n m (fun σ => (f.cut σ : ℝ) * p (lin c (chain m d σ K) / √m)) -
      p 0 * (q * ∑ x, φ x * c x)| ≤
    r * (√M * √(C ^ 2 * (2 * G + 8 * (√J * √G))) +
      √(5 * (10 * r * κ / ε₀) ^ 2 * normSq φ) * √E) +
    |p 0| * ((16 * β * κ + 4 * κ / m + 4 * κ / (n - m : ℕ) + 2 * δ) *
        (√(normSq c) * √(normSq φ))) := by
  classical
  let μ := avg n m (fun σ => (f.cut σ : ℝ) * p (lin c (chain m d σ K) / √m))
  let w := tilt n m t u φ
  let P := fun i => rowPos n m d (repN t u rep i) K
  let T := fun i σ => (f.rowCut (repN t u rep i) σ : ℝ)
  let Y := fun i (σ : Equiv.Perm (Fin n)) => lin c (σ • P i) / √m
  let Y' := fun i (σ : Equiv.Perm (Fin n)) =>
    freeY m c (σ • holes n m t) (σ • reps n (u + t - 1)) (σ • P i)
  let Z := fun i => dmean n m t u w (fun σ => lin c (σ • P i))
  let R := fun i => dmean n m t u w (fun σ => T i σ * p (Y' i σ))
  let E₁ := √M * √(C ^ 2 * (2 * G + 8 * (√J * √G)))
  let E₂ := √(5 * (10 * r * κ / ε₀) ^ 2 * normSq φ) * √E
  have zero : avg n m (fun σ => lin c (chain m d σ K)) = 0 := by
    have a := avg_lin (n := n) (m := m) (.inl rfl) (A := start n m d K ∩ inside n m)
      inter_subset_right (c := c) hc.1
    have b := avg_lin (n := n) (m := m) (.inr rfl) (A := start n m d K \ inside n m)
      (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2) (c := c) hc.2
    have eq : avg n m (fun σ => lin c (chain m d σ K)) =
        avg n m (fun σ => lin c (σ • (start n m d K ∩ inside n m))) +
        avg n m (fun σ => lin c (σ • (start n m d K \ inside n m))) := by
      rw [← avg_add]
      exact avg_congr fun σ _ => by rw [chain_eq]; exact lin_split c σ _
    rw [eq, a, b, add_zero]
  have one (i : ℕ) (hi : i < r) : |R i - μ - p 0 * Z i| ≤ E₁ + E₂ := by
    let t₁ := dmean n m t u w (fun σ => T i σ * p (Y i σ))
    have hD : repN t u rep i = u + t - 1 ∨ repN t u rep i = 0 := by
      rw [repN_cases]
      split <;> simp
    have ha : |R i - t₁| ≤ E₁ :=
      dmean_test_gap (tilt_nonneg g) (T i) (Y i) (Y' i) p hC hp (hT i hi) (hY i hi) (hG i hi)
    have hb : |t₁ - μ - p 0 * Z i| ≤ E₂ := by
      have h := tilted_true_test s f g hD p hE
      rw [zero, sub_zero] at h
      exact h
    calc
      _ = |(R i - t₁) + (t₁ - μ - p 0 * Z i)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ha hb)
  have sum_err : |(∑ i ∈ range r, R i) - r * μ - p 0 * (∑ i ∈ range r, Z i)| ≤
      r * (E₁ + E₂) := by
    have eq : (∑ i ∈ range r, (R i - μ - p 0 * Z i)) =
        (∑ i ∈ range r, R i) - r * μ - p 0 * (∑ i ∈ range r, Z i) := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    rw [← eq]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => one i (mem_range.mp hi)).trans_eq
      (by rw [sum_const, card_range, nsmul_eq_mul]))
  have shift := mean_shift s g h2t hc hrep hrep2 q1 q2
  change |(∑ i ∈ range r, Z i) - q * ∑ x, φ x * c x| ≤ _ at shift
  change |(∑ i ∈ range r, R i) - r * μ - p 0 * (q * ∑ x, φ x * c x)| ≤ _
  calc
    _ = |((∑ i ∈ range r, R i) - r * μ - p 0 * (∑ i ∈ range r, Z i)) +
        p 0 * ((∑ i ∈ range r, Z i) - q * ∑ x, φ x * c x)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add sum_err (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left shift (abs_nonneg _)))

end Last
