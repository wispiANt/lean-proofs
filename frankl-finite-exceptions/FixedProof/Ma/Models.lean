module

public import FixedProof.Ma.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section

/-! Ma, arXiv:2612.29659, Section 2: comparison of consecutive models. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- Ma's `C_j` -/
def cc (r : ℕ) (w : ℕ → ℕ) (s j : ℕ) : ℕ := ∑ l ∈ Icc (j + 1) r, r.choose l * w (s + l - j)

/-- the loss in the step to index `s` -/
def loss (r p : ℕ) (w : ℕ → ℕ) (s : ℕ) : ℕ := ∑ j ∈ Icc 1 s, cc r w s j * p.choose (s - j)

theorem cc_zero {w : ℕ → ℕ} {j : ℕ} (h : r ≤ j) : cc r w s j = 0 := by
  rw [cc, Icc_eq_empty (by omega), sum_empty]

theorem loss_eq (w : ℕ → ℕ) : loss r p w s = ∑ j ∈ Icc 1 (r - 1), cc r w s j * if j ≤ s then p.choose (s - j) else 0 := by
  have h1 : ∑ j ∈ Icc 1 (r - 1), cc r w s j * (if j ≤ s then p.choose (s - j) else 0) =
      ∑ j ∈ (Icc 1 (r - 1)).filter (· ≤ s), cc r w s j * p.choose (s - j) := by
    rw [sum_filter]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [h1, loss]
  symm
  refine sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
  · simp only [mem_filter, mem_Icc] at hj ⊢; omega
  · simp only [mem_filter, mem_Icc] at hj hj'
    rw [cc_zero (by omega), zero_mul]

/-- a sum over an antidiagonal as a double sum -/
theorem vand (p r j : ℕ) (hj : j ≤ s) : (p + r).choose j =
    ∑ x ∈ range (s + 1), ∑ l ∈ range (r + 1), if x + l = j then p.choose x * r.choose l else 0 := by
  rw [Nat.add_choose_eq, ← sum_product', ← sum_filter]
  symm
  refine sum_subset_zero_on_sdiff (fun x hx => ?_) (fun x hx => ?_) (fun _ _ => rfl)
  · exact mem_antidiagonal.mpr (mem_filter.mp hx).2
  · obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    have h1 := mem_antidiagonal.mp h1
    rw [mem_filter, mem_product, mem_range, mem_range] at h2
    rw [Nat.choose_eq_zero_of_lt (show r < x.2 by omega), mul_zero]

/-- the completions of an `x`-set on `[p]`, sorted by the trace on the next `r` points -/
theorem wt_split (h : p + r ≤ n) (x : ℕ) :
    wt n d p x = ∑ l ∈ range (r + 1), r.choose l * wt n d (p + r) (x + l) := by
  unfold wt
  split_ifs with hx
  · rw [show n - p = r + (n - (p + r)) by omega, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have e : ∀ l, r.choose l * (if x + l ≤ d then (n - (p + r)).choose (d - (x + l)) else 0) =
      if l ≤ d - x then r.choose l * (n - (p + r)).choose (d - x - l) else 0 := fun l => by
        by_cases h1 : x + l ≤ d
        · rw [ite_eq_left h1, ite_eq_left (by omega), Nat.sub_sub]
        · rw [ite_eq_right h1, ite_eq_right (by omega), mul_zero]
    simp_rw [e]
    rw [← sum_filter]
    symm
    refine sum_subset_zero_on_sdiff (fun l hl => ?_) (fun l hl => ?_) (fun _ _ => rfl)
    · simp only [mem_filter, mem_range] at hl ⊢; omega
    · simp only [mem_sdiff, mem_filter, mem_range] at hl
      rw [Nat.choose_eq_zero_of_lt (show r < l by omega), zero_mul]
  · exact (sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), mul_zero]).symm

/-- Ma: `b_s - b_{s-1} = w_s C(p,s) - ∑ C_j C(p,s-j)` -/
theorem bs_step (hs : 1 ≤ s) (h : t + r * s ≤ n) :
    bs r t n d s + loss r (t + r * (s - 1)) (wt n d (t + r * s)) s =
    bs r t n d (s - 1) + wt n d (t + r * s) s * (t + r * (s - 1)).choose s := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hm : t + r * (s + 1) = t + r * s + r := by ring
  rw [hm] at h ⊢
  set p := t + r * s with hp
  set w := wt n d (p + r) with hw
  have e1 : bs r t n d (s + 1) = ∑ x ∈ range (s + 2), ∑ l ∈ range (r + 1),
      if x + l ≤ s + 1 then p.choose x * r.choose l * w (x + l) else 0 := by
    rw [bs, hm, ms]
    have : ∀ j ∈ range (s + 1 + 1), (p + r).choose j * w j = ∑ x ∈ range (s + 2), ∑ l ∈ range (r + 1),
        if x + l = j then p.choose x * r.choose l * w (x + l) else 0 := fun j hj => by
      rw [vand p r j (Nat.lt_succ_iff.mp (mem_range.mp hj)), sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun l _ => ?_
      split_ifs with h
      · rw [h]
      · simp
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_ite_eq]
    simp only [mem_range, Nat.lt_succ_iff]
  have e2 : bs r t n d s = ∑ x ∈ range (s + 1), ∑ l ∈ range (r + 1), p.choose x * r.choose l * w (x + l) := by
    rw [bs, ms]
    refine sum_congr rfl fun x _ => ?_
    rw [wt_split h, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have e3 : loss r p w (s + 1) = ∑ x ∈ range (s + 1), ∑ l ∈ range (r + 1),
      if x + l ≤ s + 1 then 0 else p.choose x * r.choose l * w (x + l) := by
    rw [loss]
    refine sum_bij' (fun j _ => s + 1 - j) (fun x _ => s + 1 - x) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
    · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
    · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
    · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
    · intro j hj
      simp only [mem_Icc] at hj
      rw [cc, sum_mul]
      have : ∀ l, (if s + 1 - j + l ≤ s + 1 then 0 else p.choose (s + 1 - j) * r.choose l * w (s + 1 - j + l)) =
        if j < l then p.choose (s + 1 - j) * r.choose l * w (s + 1 - j + l) else 0 := fun l => by
          by_cases h : j < l
          · rw [ite_eq_left h, ite_eq_right (by omega)]
          · rw [ite_eq_right h, ite_eq_left (by omega)]
      simp_rw [this]
      rw [← sum_filter]
      refine sum_congr ?_ fun l hl => ?_
      · ext l; simp only [mem_Icc, mem_filter, mem_range]; omega
      · simp only [mem_filter] at hl
        rw [show s + 1 + l - j = s + 1 - j + l by omega]; ring
  rw [e1, e2, e3, sum_range_succ, add_right_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => by split_ifs <;> simp
  · rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [mul_comm]
    · intro l _ hl; rw [ite_eq_right (by omega)]
end Ma
