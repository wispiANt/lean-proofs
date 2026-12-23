module

public import Zhang113.Balance
public import Zhang113.Estimate

@[expose] public section

/-! Column identities and bound (§3 of `informal-proof.md`), weights (§1) and forward theorem. -/

open Matrix Finset
set_option linter.deprecated false
noncomputable section
namespace Zhang113

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
lemma sign_abs (s : I → Bool) (i : I) : |sign s i| = 1 := by
  unfold sign
  split <;> simp

lemma moment_self {q : I → Cube I → ℝ} (hu : ∀ i, ∑ s, q i s = 1) (i : I) :
    moment q i i = 1 := by simp [moment, hu]

omit [DecidableEq I] in
/-- In the quadratic form of lᵢXᵢⱼ, off-diagonal terms cancel in pairs, leaving the diagonal. -/
lemma balanced_form {X : I → I → ℝ} {l : I → ℝ} (hd : ∀ i, X i i = 1)
    (hb : ∀ i j, i ≠ j → l i * X i j + l j * X j i = 0) (w : I → ℝ) :
    ∑ i, ∑ k, l i * w i * w k * X i k = ∑ i, l i * w i ^ 2 := by
  have h : ∑ i, ∑ k, (l i * w i * w k * X i k + l k * w k * w i * X k i) =
      ∑ i, 2 * (l i * w i ^ 2) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_single i]
    · rw [hd]; ring
    · intro k _ hk
      linear_combination w i * w k * hb i k hk.symm
    · simp
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i k ↦ l k * w k * w i * X k i), ← mul_sum] at h
  linarith

/-- The column bound obtained from the balanced distribution. -/
theorem column (A : Matrix I I ℝ) (z : Cube I → I → ℝ) (hz : ∀ s i, 0 < z s i)
    (hu : ∀ s j, |∑ i, z s i * sign s i * A i j| < z s j)
    (μ : I → ℝ) (hμ : ∀ i, 0 < μ i) (hμ' : ∀ i, μ i ≤ 1 / 2) (hs : ∑ i, μ i = 1)
    (hA : ∀ j, |A j j| < 1) {p : Cube I → ℝ} (hp : p ∈ stdSimplex ℝ (Cube I))
    (hb : ∀ i j, i ≠ j →
      1 / μ i * moment (prob z p) i j + 1 / μ j * moment (prob z p) j i = 0) (j : I) :
    ∑ i, μ i * (mass z p i * A i j) ^ 2 < (1 - μ j) * mass z p j ^ 2 := by
  let d := mass z p
  let q := prob z p
  let X := moment q
  let c := fun i ↦ d i * A i j
  let w := fun i ↦ if i = j then 0 else μ i * c i
  let u := fun s ↦ ∑ i, z s i * sign s i * A i j
  let φ := fun s ↦ sign s j * u s / z s j
  let T := fun s ↦ sign s j * ∑ i, w i * sign s i
  have hd := mass_pos z hz hp
  have hq (i s) : 0 ≤ q i s := mul_nonneg (hp.1 s) (div_nonneg (hz s i).le (hd i).le)
  have hq1 := prob_sum z hz hp
  have hX (i) : X i i = 1 := moment_self hq1 i
  have hdq (i s) : d i * q i s = p s * z s i := by
    change d i * (p s * (z s i / d i)) = _
    rw [← mul_div_assoc, mul_div_cancel₀ _ (hd i).ne']
  have wj : w j = 0 := if_pos rfl
  have hc (i) : c i = 1 / μ i * w i + if i = j then c j else 0 := by
    by_cases h : i = j
    · subst h; simp [wj]
    · simp only [w, if_neg h, add_zero]
      rw [← mul_assoc, one_div_mul_cancel (hμ i).ne', one_mul]
  have hφ (s) : |φ s| < 1 := by
    rw [show |φ s| = |u s| / z s j by
      simp only [φ, abs_div, abs_mul, sign_abs, one_mul, abs_of_pos (hz s j)]]
    exact (div_lt_one (hz s j)).mpr (hu s j)
  have hdφ (s) : d j * (q j s * φ s) = p s * (sign s j * u s) := by
    rw [← mul_assoc, hdq]
    simp only [φ]
    rw [mul_assoc, mul_div_cancel₀ _ (hz s j).ne']
  have hy : ∑ s, q j s * T s = ∑ i, w i * X j i := by
    simp only [T, X, moment, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun s _ ↦ by ring
  have e₁ : d j * ∑ s, q j s * φ s = d j * A j j - 1 / μ j * ∑ s, q j s * T s := by
    have h₁ : d j * ∑ s, q j s * φ s = ∑ i, c i * X i j := by
      rw [mul_sum]
      simp only [hdφ, u, X, moment, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun s _ ↦ ?_
      simp only [c]
      linear_combination (-(A i j * sign s i * sign s j)) * hdq i s
    rw [h₁, hy, mul_sum, ← sub_eq_zero, show d j * A j j = ∑ i, if i = j then c j else 0 by simp [c],
      ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases h : i = j
    · subst h; simp [wj, hX]
    · rw [if_neg h, hc i, if_neg h]
      linear_combination w i * hb i j h
  have e₂ : d j * ∑ s, q j s * (φ s * T s) =
      ∑ i, 1 / μ i * w i ^ 2 + d j * A j j * ∑ s, q j s * T s := by
    have h₁ : d j * ∑ s, q j s * (φ s * T s) = ∑ i, ∑ k, c i * w k * X i k := by
      have hs (s) : d j * (q j s * (φ s * T s)) =
          ∑ i, ∑ k, c i * w k * (q i s * (sign s i * sign s k)) := by
        have h : d j * (q j s * (φ s * T s)) = p s * (u s * ∑ k, w k * sign s k) := by
          simp only [T]
          linear_combination (sign s j * ∑ k, w k * sign s k) * hdφ s +
            p s * u s * (∑ k, w k * sign s k) * sign_sq s j
        rw [h]
        rw [show u s = ∑ i, z s i * sign s i * A i j from rfl, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        simp only [c]
        linear_combination (-(A i j * sign s i * w k * sign s k)) * hdq i s
      rw [mul_sum]
      simp only [hs, X, moment, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm]
    rw [h₁, hy, ← balanced_form hX hb w, mul_sum,
      show ∑ i, d j * A j j * (w i * X j i) =
        ∑ i, ∑ k, (if i = j then c j else 0) * w k * X i k by
        simp [ite_mul, c, mul_assoc], ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [hc i]
    ring
  have hN : 0 ≤ ∑ i, 1 / μ i * w i ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (one_div_pos.mpr (hμ i)).le (sq_nonneg _)
  have hT (s) : T s ^ 2 ≤ (1 - μ j) * ∑ i, 1 / μ i * w i ^ 2 := by
    have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (r := fun i ↦ w i * sign s i) (f := fun i ↦ if i = j then 0 else μ i)
      (g := fun i ↦ 1 / μ i * w i ^ 2)
      (fun i _ ↦ by split <;> simp [(hμ i).le])
      (fun i _ ↦ mul_nonneg (one_div_pos.mpr (hμ i)).le (sq_nonneg _))
      (fun i _ ↦ by
        by_cases h : i = j
        · subst h; simp [wj]
        · rw [if_neg h, ← mul_assoc, mul_one_div_cancel (hμ i).ne', one_mul, mul_pow, sq (sign s i),
            sign_sq, mul_one])
    have e : ∑ i, (if i = j then 0 else μ i) = 1 - μ j := by
      rw [← hs, show μ j = ∑ i, if i = j then μ i else 0 by simp, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by split <;> simp
    rw [e] at h
    simpa only [T, mul_pow, sq (sign s j), sign_sq, one_mul] using h
  have h := column_estimate (hq j) (hq1 j) hφ (hμ j) (hμ' j) (hd j) (hA j) hN hT e₁ e₂
  refine lt_of_eq_of_lt ?_ h
  rw [show μ j * (d j * A j j) ^ 2 = ∑ i, if i = j then μ j * c j ^ 2 else 0 by simp [c],
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  change μ i * c i ^ 2 = _
  by_cases h : i = j
  · subst h; simp [wj]
  · simp only [w, if_neg h, add_zero]
    have := (hμ i).ne'
    field_simp

lemma diag_lt {A : Matrix I I ℝ} (h : ¬ Weak A) (j : I) : |A j j| < 1 := by
  by_contra! hj
  refine h ⟨Pi.single j 1, by simp, fun i ↦ ?_⟩
  by_cases e : i = j
  · subst e; simpa using hj
  · simp [e]

/-- Weights form of the conjecture: `μ` is a probability vector with entries at most one half. -/
theorem weighted (A : Matrix I I ℝ) (μ : I → ℝ) (hμ : ∀ i, 0 < μ i) (hμ' : ∀ i, μ i ≤ 1 / 2)
    (hs : ∑ i, μ i = 1) (hA : ∀ i, 1 ≤ μ i * (1 + ∑ j, A i j ^ 2)) : Weak A := by
  by_contra hn
  have : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hs
  choose z hz hu using dual A hn
  obtain ⟨p, hp, hb⟩ := balance z hz (fun i ↦ 1 / μ i) fun i ↦ one_div_pos.mpr (hμ i)
  have h := sum_lt_sum_of_nonempty univ_nonempty fun j _ ↦
    column A z hz hu μ hμ hμ' hs (diag_lt hn) hp hb j
  apply h.not_ge
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [mul_pow, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (hA i) (sq_nonneg (mass z p i))]

omit [DecidableEq I] in
/-- Weights between `1/(1+R)` and one half, by interpolation. -/
lemma exists_weights (hn : 2 ≤ Fintype.card I) (R : I → ℝ) (h₁ : ∀ i, 1 ≤ R i)
    (h₂ : ∑ i, 1 / (1 + R i) ≤ 1) :
    ∃ μ : I → ℝ, (∀ i, 1 / (1 + R i) ≤ μ i) ∧ (∀ i, μ i ≤ 1 / 2) ∧ ∑ i, μ i = 1 := by
  have hl (i) : 1 / (1 + R i) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [h₁ i])
  set L := ∑ i, 1 / (1 + R i) with hL
  have hc : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  rcases h₂.eq_or_lt with e | e
  · exact ⟨fun i ↦ 1 / (1 + R i), fun _ ↦ le_rfl, hl, e⟩
  let t := (1 - L) / ((Fintype.card I : ℝ) / 2 - L)
  have hD : 0 < (Fintype.card I : ℝ) / 2 - L := by linarith
  have t0 : 0 ≤ t := div_nonneg (by linarith) hD.le
  have t1 : t ≤ 1 := (div_le_one hD).mpr (by linarith)
  refine ⟨fun i ↦ 1 / (1 + R i) + t * (1 / 2 - 1 / (1 + R i)), fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg t0 (by linarith [hl i]))
  · nlinarith [mul_le_mul_of_nonneg_right t1 (show 0 ≤ 1 / 2 - 1 / (1 + R i) by linarith [hl i])]
  · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← hL]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    have : t * ((Fintype.card I : ℝ) / 2 - L) = 1 - L := div_mul_cancel₀ _ hD.ne'
    linear_combination this

/-- Zhang's Conjecture 1.13 over an arbitrary finite index type. -/
theorem forward (A : Matrix I I ℝ) (hn : 2 ≤ Fintype.card I) (h₁ : ∀ i, 1 ≤ ∑ j, A i j ^ 2)
    (h₂ : ∑ i, 1 / (1 + ∑ j, A i j ^ 2) ≤ 1) : Weak A := by
  obtain ⟨μ, hl, hu, hs⟩ := exists_weights hn _ h₁ h₂
  have hp (i) : 0 < 1 + ∑ j, A i j ^ 2 := by linarith [h₁ i]
  exact weighted A μ (fun i ↦ (one_div_pos.mpr (hp i)).trans_le (hl i)) hu hs
    fun i ↦ (div_le_iff₀ (hp i)).mp (hl i)

end Zhang113
