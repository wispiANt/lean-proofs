module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic

@[expose] public section

/-! Gaussian bisection coordinates (§3.2).
The partial-sum recursion and isometry proofs are reused from
earlier work on this problem.
-/

open Finset

namespace Diffuse

/-- The partial sums over the first `i` positions, `S` being the sum over the interval. -/
noncomputable def gsum (l α : ℕ) (S : ℝ) (i : ℕ) (w : ℕ → ℝ) : ℝ :=
  if l ≤ 1 then (if i = 0 then 0 else S)
  else if i ≤ l / 2 then
    gsum (l / 2) α ((l / 2 : ℕ) / l * S + √((l / 2 : ℕ) * (l - (l / 2 : ℕ)) / l) * w (α + l / 2)) i w
  else (l / 2 : ℕ) / l * S + √((l / 2 : ℕ) * (l - (l / 2 : ℕ)) / l) * w (α + l / 2) +
    gsum (l - l / 2) (α + l / 2)
      (S - ((l / 2 : ℕ) / l * S + √((l / 2 : ℕ) * (l - (l / 2 : ℕ)) / l) * w (α + l / 2)))
      (i - l / 2) w
termination_by l
decreasing_by all_goals omega

lemma gsum_add (l : ℕ) : ∀ (α i : ℕ) (S S' : ℝ) (w w' : ℕ → ℝ),
    gsum l α (S + S') i (w + w') = gsum l α S i w + gsum l α S' i w' := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α i S S' w w'
    by_cases h1 : l ≤ 1
    · rw [gsum, gsum.eq_1 l α S, gsum.eq_1 l α S', ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]
      split_ifs <;> simp
    rw [gsum, gsum.eq_1 l α S, gsum.eq_1 l α S', ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : i ≤ l / 2
    · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2, ← ih _ (by omega)]
      congr 1; simp only [Pi.add_apply]; ring
    · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2]
      rw [add_add_add_comm, ← ih _ (by omega)]
      congr 1
      · simp only [Pi.add_apply]; ring
      · congr 1; simp only [Pi.add_apply]; ring

lemma gsum_smul (l : ℕ) : ∀ (α i : ℕ) (c S : ℝ) (w : ℕ → ℝ),
    gsum l α (c * S) i (c • w) = c * gsum l α S i w := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α i c S w
    by_cases h1 : l ≤ 1
    · rw [gsum, gsum.eq_1 l α S, ite_eq_left h1, ite_eq_left h1]
      split_ifs <;> simp
    rw [gsum, gsum.eq_1 l α S, ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : i ≤ l / 2
    · rw [ite_eq_left h2, ite_eq_left h2, ← ih _ (by omega)]
      congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · rw [ite_eq_right h2, ite_eq_right h2, mul_add, ← ih _ (by omega)]
      congr 1
      · simp only [Pi.smul_apply, smul_eq_mul]; ring
      · congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma gsum_zero (l : ℕ) : ∀ (α : ℕ) (S : ℝ) (w : ℕ → ℝ), gsum l α S 0 w = 0 := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α S w
    rw [gsum]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd rfl h2
    · exact ih _ (by omega) _ _ _
    · omega

lemma gsum_full (l : ℕ) : ∀ (α : ℕ) (S : ℝ) (w : ℕ → ℝ), 1 ≤ l → gsum l α S l w = S := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α S w hl
    rw [gsum]
    split_ifs with h1 h2 h3
    · omega
    · rfl
    · omega
    · rw [ih _ (by omega) _ _ _ (by omega)]; ring

/-- The sum over the left half. -/
noncomputable def lsum (l α : ℕ) (S : ℝ) (w : ℕ → ℝ) : ℝ :=
  (l / 2 : ℕ) / l * S + √((l / 2 : ℕ) * (l - (l / 2 : ℕ)) / l) * w (α + l / 2)

lemma gsum_left {l α i : ℕ} {S : ℝ} {w : ℕ → ℝ} (hl : 2 ≤ l) (hi : i ≤ l / 2) :
    gsum l α S i w = gsum (l / 2) α (lsum l α S w) i w := by
  rw [gsum, ite_eq_right (by omega), ite_eq_left hi]; rfl

lemma gsum_right {l α j : ℕ} {S : ℝ} {w : ℕ → ℝ} (hl : 2 ≤ l) :
    gsum l α S (l / 2 + j) w =
      lsum l α S w + gsum (l - l / 2) (α + l / 2) (S - lsum l α S w) j w := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [add_zero, gsum_left hl le_rfl, gsum_full _ _ _ _ (by omega), gsum_zero, add_zero]
  · rw [gsum, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]; rfl

/-- **Sum of the squares of the increments.** -/
theorem gsum_sq (l : ℕ) : ∀ (α : ℕ) (S : ℝ) (w : ℕ → ℝ), 1 ≤ l →
    ∑ i ∈ range l, (gsum l α S (i + 1) w - gsum l α S i w) ^ 2 =
      S ^ 2 / l + ∑ m ∈ Ico (α + 1) (α + l), w m ^ 2 := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α S w hl
    rcases hl.eq_or_lt with rfl | hl
    · rw [sum_range_one, gsum_zero, show 0 + 1 = 1 from rfl, gsum_full _ _ _ _ le_rfl]; simp
    have e1 : ∑ i ∈ range l, (gsum l α S (i + 1) w - gsum l α S i w) ^ 2 =
        ∑ i ∈ range (l / 2), (gsum (l / 2) α (lsum l α S w) (i + 1) w -
          gsum (l / 2) α (lsum l α S w) i w) ^ 2 +
        ∑ i ∈ range (l - l / 2), (gsum (l - l / 2) (α + l / 2) (S - lsum l α S w) (i + 1) w -
          gsum (l - l / 2) (α + l / 2) (S - lsum l α S w) i w) ^ 2 := by
      conv_lhs => rw [show l = l / 2 + (l - l / 2) by omega, sum_range_add]
      rw [show l / 2 + (l - l / 2) = l by omega]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have := mem_range.1 hi
        rw [gsum_left hl (by omega), gsum_left hl (by omega)]
      · refine sum_congr rfl fun i _ => ?_
        rw [add_assoc, gsum_right hl, gsum_right hl, add_sub_add_left_eq_sub]
    have e2 : ∑ m ∈ Ico (α + 1) (α + l), w m ^ 2 = ∑ m ∈ Ico (α + 1) (α + l / 2), w m ^ 2 +
        w (α + l / 2) ^ 2 + ∑ m ∈ Ico (α + l / 2 + 1) (α + l / 2 + (l - l / 2)), w m ^ 2 := by
      rw [← sum_Ico_succ_top (by omega), sum_Ico_consecutive _ (by omega) (by omega),
        show α + l / 2 + (l - l / 2) = α + l by omega]
    rw [e1, e2, ih _ (by omega) _ _ _ (by omega), ih _ (by omega) _ _ _ (by omega)]
    have h0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    have h1 : (0 : ℝ) < (l / 2 : ℕ) := by exact_mod_cast (by omega : 0 < l / 2)
    have h2 : (0 : ℝ) < l - (l / 2 : ℕ) := by
      rw [sub_pos]; exact_mod_cast (by omega : l / 2 < l)
    have e3 : lsum l α S w ^ 2 / (l / 2 : ℕ) + (S - lsum l α S w) ^ 2 / (l - l / 2 : ℕ) =
        S ^ 2 / l + w (α + l / 2) ^ 2 := by
      rw [Nat.cast_sub (by omega : l / 2 ≤ l)]
      unfold lsum
      have ht := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (l / 2 : ℕ) * (l - (l / 2 : ℕ)) / l)
      generalize √(((l / 2 : ℕ) : ℝ) * (l - (l / 2 : ℕ)) / l) = τ at *
      generalize ((l / 2 : ℕ) : ℝ) = s at *
      generalize w (α + l / 2) = z
      have : (s / l * S + τ * z) ^ 2 / s + (S - (s / l * S + τ * z)) ^ 2 / (l - s) =
          S ^ 2 / l + τ ^ 2 * (l / (s * (l - s))) * z ^ 2 := by field_simp; ring
      rw [this, ht]; field_simp
    linarith

/-- Extension by zero. -/
noncomputable def ext0 {n : ℕ} (x : Fin n → ℝ) (m : ℕ) : ℝ := if h : m < n then x ⟨m, h⟩ else 0

/-- The normal vector whose partial sums are `gsum`. -/
noncomputable def nvec {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  gsum n 0 (√n * ext0 x 0) (i + 1) (ext0 x) - gsum n 0 (√n * ext0 x 0) i (ext0 x)

lemma nvec_add {n : ℕ} (x y : Fin n → ℝ) (i : ℕ) : nvec (x + y) i = nvec x i + nvec y i := by
  have e : ext0 (x + y) = ext0 x + ext0 y := by
    funext m; simp only [ext0, Pi.add_apply]; split_ifs <;> simp
  unfold nvec
  rw [e, Pi.add_apply, mul_add, gsum_add, gsum_add]; ring

lemma nvec_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (i : ℕ) : nvec (c • x) i = c * nvec x i := by
  have e : ext0 (c • x) = c • ext0 x := by
    funext m; simp only [ext0, Pi.smul_apply]; split_ifs <;> simp
  unfold nvec
  rw [e, Pi.smul_apply, smul_eq_mul, mul_left_comm, gsum_smul, gsum_smul]; ring

lemma nvec_sum {n : ℕ} (x : Fin n → ℝ) (j : ℕ) :
    ∑ i ∈ range j, nvec x i = gsum n 0 (√n * ext0 x 0) j (ext0 x) := by
  unfold nvec
  rw [sum_range_sub (fun i => gsum n 0 (√n * ext0 x 0) i (ext0 x)), gsum_zero, sub_zero]

lemma nvec_sq {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∑ i : Fin n, nvec x i ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : ∑ i : Fin n, x i ^ 2 = ∑ i ∈ range n, ext0 x i ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ext0 x i ^ 2)]
    refine sum_congr rfl fun i _ => ?_
    simp [ext0]
  rw [Fin.sum_univ_eq_sum_range (fun i => nvec x i ^ 2), e1]
  unfold nvec
  rw [gsum_sq n 0 _ _ hn, mul_pow, Real.sq_sqrt hn0.le, mul_div_cancel_left₀ _ hn0.ne', zero_add,
    zero_add, range_eq_Ico, sum_eq_sum_Ico_succ_bot (a := 0) (b := n) (by omega)]

/-- The isometry from the independent coordinates to the normal vector of the coupling. -/
noncomputable def giso (n : ℕ) (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun x => WithLp.toLp 2 fun i : Fin n => nvec x.ofLp i
      map_add' := fun x y => by ext i; simp [nvec_add]
      map_smul' := fun c x => by ext i; simp [nvec_smul]
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simpa using nvec_sq hn x.ofLp }
    rfl

lemma giso_apply {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    giso n hn x i = nvec x.ofLp i := rfl

end Diffuse
