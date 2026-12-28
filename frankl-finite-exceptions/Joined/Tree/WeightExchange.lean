module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Joined.LastTools.Esymm

@[expose] public section

open Finset LastTools

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- Weighted count of one-label extensions, using the minimum weight. -/
theorem es_extension_lower (A : Finset α) (w : α → ℝ) (k : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ x ∈ A, ε ≤ w x) (hk : k ≤ A.card) :
    (ε * ((A.card : ℝ) - k)) * es A w k ≤ ((k : ℝ) + 1) * es A w (k + 1) := by
  have hterm (x : α) (hx : x ∈ A) :
      w x * es (A.erase x) w k =
        ∑ T ∈ A.powersetCard k, if x ∈ T then 0 else (∏ y ∈ T, w y) * w x := by
    have H : (A.erase x).powersetCard k = (A.powersetCard k).filter (fun T => x ∉ T) := by
      ext T
      simp only [mem_powersetCard, mem_filter, subset_erase]
      tauto
    rw [es, H, sum_filter, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : x ∈ T <;> simp [h, mul_comm]
  rw [succ_mul_es, sum_congr rfl hterm, sum_comm, es, mul_sum]
  refine sum_le_sum fun T hT => ?_
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
  have hweight : ∀ x ∈ T, 0 ≤ w x := fun x hx => hε.trans (hw x (hsub hx))
  have hsum : ε * ((A.card : ℝ) - k) ≤ ∑ x ∈ A \ T, w x := by
    have H := sum_le_sum (s := A \ T) fun x hx => hw x (mem_sdiff.mp hx).1
    simpa only [sum_const, nsmul_eq_mul, card_sdiff_of_subset hsub, hcard, Nat.cast_sub hk,
      mul_comm ε] using H
  have hrest : ∑ x ∈ A, (if x ∈ T then 0 else (∏ y ∈ T, w y) * w x) =
      (∏ y ∈ T, w y) * ∑ x ∈ A \ T, w x := by
    have hfilter : A \ T = A.filter (fun x => x ∉ T) := by ext; simp
    rw [mul_sum, hfilter]
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ T <;> simp [hx]
  rw [hrest, mul_comm (ε * ((A.card : ℝ) - k))]
  exact mul_le_mul_of_nonneg_left hsum (prod_nonneg hweight)

private theorem log_sub_le_normalized {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log u - Real.log v ≤ (u - v) / v := by
  rw [← Real.log_div hu.ne' hv.ne', sub_div, div_self hv.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hu hv)

/-- One-cell log-likelihood exchange bound for §25.3(b). Here `A` is
the common portion of the cell and its two alternatives insert `x` and `y`.
The size of the cell before exchange is `A.card + 1`. -/
theorem logWeightExchange (A : Finset α) (w : α → ℝ) (k : ℕ) (ε : ℝ)
    {x y : α} (hx : x ∉ A) (hy : y ∉ A)
    (hε : 0 < ε) (hw : ∀ z ∈ A, ε ≤ w z) (hwx : ε ≤ w x) (hwy : ε ≤ w y)
    (hk : k + 1 ≤ A.card) :
    |Real.log (es (insert x A) w (k + 1)) -
        Real.log (es (insert y A) w (k + 1))| ≤
      (((k : ℝ) + 1) / (ε * ((A.card : ℝ) - k))) * |w x - w y| := by
  have hC : 0 < ε * ((A.card : ℝ) - k) := by
    apply mul_pos hε
    have : (k : ℝ) + 1 ≤ A.card := by exact_mod_cast hk
    linarith
  have hA := es_pos (fun z hz => hε.trans_le (hw z hz)) hk
  have hAk := es_nonneg (fun z hz => hε.le.trans (hw z hz)) k
  have hratio : es A w k ≤ (((k : ℝ) + 1) / (ε * ((A.card : ℝ) - k))) *
      es A w (k + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hC, mul_comm (es A w k)]
    exact es_extension_lower A w k ε hε.le hw (by omega)
  have haux (u v : ℝ) (hu : ε ≤ u) (hv : ε ≤ v) :
      Real.log (es A w (k + 1) + u * es A w k) -
        Real.log (es A w (k + 1) + v * es A w k) ≤
        (((k : ℝ) + 1) / (ε * ((A.card : ℝ) - k))) * |u - v| := by
    have hU : 0 < es A w (k + 1) + u * es A w k :=
      add_pos_of_pos_of_nonneg hA (mul_nonneg (hε.le.trans hu) hAk)
    have hV : 0 < es A w (k + 1) + v * es A w k :=
      add_pos_of_pos_of_nonneg hA (mul_nonneg (hε.le.trans hv) hAk)
    refine (log_sub_le_normalized hU hV).trans ?_
    rw [div_le_iff₀ hV]
    have hcoef : 0 ≤ ((k : ℝ) + 1) / (ε * ((A.card : ℝ) - k)) :=
      div_nonneg (by positivity) hC.le
    have hbound := mul_le_mul_of_nonneg_left hratio (abs_nonneg (u - v))
    have hmon := mul_le_mul_of_nonneg_right (le_abs_self (u - v)) hAk
    have hextra := mul_nonneg (mul_nonneg hcoef (abs_nonneg (u - v)))
      (mul_nonneg (hε.le.trans hv) hAk)
    nlinarith
  rw [es_insert hx, es_insert hy, abs_le]
  exact ⟨by simpa only [neg_le_sub_iff_le_add, sub_le_iff_le_add, abs_sub_comm, add_comm]
    using haux (w y) (w x) hwy hwx, haux (w x) (w y) hwx hwy⟩

end WindowTree
