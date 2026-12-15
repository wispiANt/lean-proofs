module

public import Mathlib

@[expose] public section

namespace Brualdi

noncomputable section
namespace Truncation
open Filter

/-- Cut off the density at the breakpoint indexed by n + 2. -/
def cap (n : ℕ) (t : ℝ) : ℝ := min t (2 / (n + 2 : ℝ))

/-- The first n constant-slope pieces, starting with the highest densities. -/
def pieces (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (cap i t - cap (i+1) t) / (2 * (i + 2 : ℝ))

/-- A quadratic tail below the last breakpoint. -/
def F (n : ℕ) (t : ℝ) : ℝ := pieces n t + cap n t ^ 2 / 8

lemma cap_zero {t : ℝ} (ht : t ≤ 1) : cap 0 t = t := by
  norm_num [cap, min_eq_left ht]

lemma width_bound (n j : ℕ) {u t : ℝ} (hut : u ≤ t) (hjt : (j : ℝ)*t ≤ 2) :
    2 * (j : ℝ) * ((cap n t - cap (n+1) t) / (2 * (n + 2 : ℝ)) -
      (cap n u - cap (n+1) u) / (2 * (n + 2 : ℝ))) ≤
    (cap n t - cap n u) - (cap (n+1) t - cap (n+1) u) := by
  have hcut : 2 / ((↑(n+1 : ℕ) : ℝ) + 2) ≤ 2 / (n + 2 : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    push_cast
    linarith
  by_cases hj : j ≤ n+2
  · have hw : 0 ≤ (cap n t - cap n u) - (cap (n+1) t - cap (n+1) u) := by
      unfold cap
      simp only [min_def]
      split_ifs <;> linarith
    have hj' : (j : ℝ) ≤ n + 2 := by exact_mod_cast hj
    rw [← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hj') hw]
  · have ht : t ≤ 2 / ((↑(n+1 : ℕ) : ℝ) + 2) := by
      have hj' : ((↑(n+1 : ℕ) : ℝ) + 2) ≤ j := by exact_mod_cast (show n+1+2 ≤ j by omega)
      have jp : (0 : ℝ) < j := by linarith
      exact (show t ≤ 2 / (j : ℝ) from (le_div_iff₀ jp).mpr (by linarith)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hj')
    simp only [cap, min_eq_left ht, min_eq_left (ht.trans hcut),
      min_eq_left (hut.trans ht), min_eq_left (hut.trans (ht.trans hcut))]
    simp

lemma pieces_bound (n j : ℕ) {u t : ℝ} (hut : u ≤ t) (ht : t ≤ 1)
    (hjt : (j : ℝ)*t ≤ 2) :
    2 * (j : ℝ) * (pieces n t - pieces n u) ≤ t-u - (cap n t - cap n u) := by
  induction n with
  | zero => simp [pieces, cap_zero ht, cap_zero (hut.trans ht)]
  | succ n ih =>
    simp only [pieces, Finset.sum_range_succ] at ih ⊢
    linarith only [ih, width_bound n j hut hjt]

lemma secant (n j : ℕ) {u t : ℝ} (hut : u ≤ t) (ht : t ≤ 1)
    (hjt : (j : ℝ)*t ≤ 2) :
    2 * (j : ℝ) * (F n t - F n u) ≤ t-u := by
  have h₁ : cap n u ≤ cap n t := min_le_min_right _ hut
  have h₂ : (j : ℝ) * cap n t ≤ 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg j)).trans hjt
  have h₃ := (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg j)).trans h₂
  unfold F
  nlinarith only [pieces_bound n j hut ht hjt,
    mul_nonneg (sub_nonneg.mpr h₁)
      (show 0 ≤ 4 - j * cap n t - j * cap n u by linarith)]

lemma F_zero (n : ℕ) : F n 0 = 0 := by
  have hc (i : ℕ) : cap i 0 = 0 := min_eq_left (by positivity)
  simp [F, pieces, hc]

lemma cap_one (n : ℕ) : cap n 1 = 2 / (n + 2 : ℝ) := by
  apply min_eq_right
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma endpoint (n : ℕ) :
    F n 1 = (∑ i ∈ Finset.range (n+2), (1 : ℝ) / (i : ℝ)^2) - 3/2 +
      1 / (n + 2 : ℝ) + 1 / (2 * (n + 2 : ℝ)^2) := by
  induction n with
  | zero => norm_num [F, pieces, cap_one, Finset.sum_range_succ]
  | succ n ih =>
    have h : F (n+1) 1 = F n 1 - cap n 1 ^ 2 / 8 +
        (cap n 1 - cap (n+1) 1) / (2 * (n + 2 : ℝ)) + cap (n+1) 1 ^ 2 / 8 := by
      simp only [F, pieces, Finset.sum_range_succ]
      ring
    rw [h, ih, cap_one, cap_one, Finset.sum_range_succ _ (n+2)]
    push_cast
    field_simp
    ring

/-- Scale the distance estimate back from density to the original count. -/
def budget (M e n : ℕ) : ℝ :=
  (e : ℝ)/2 - M * F n (e / (M : ℝ))

lemma budget_step {M e d k : ℕ} (hM : 0 < M) (he : e ≤ M) (hk : 2 ≤ k)
    (hg : 2*k*e ≤ 4*M) (hd : d+2*k = e) (n : ℕ) :
    ((k-1 : ℕ) : ℝ) + budget M d n ≤ budget M e n := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  have he' : (e : ℝ) ≤ M := by exact_mod_cast he
  have hd' : (d : ℝ) + 2*k = e := by exact_mod_cast hd
  have hg' : 2*(k : ℝ)*e ≤ 4*M := by exact_mod_cast hg
  have h := secant n k (u := (d : ℝ)/M) (t := (e : ℝ)/M)
    (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hp.le)
    ((div_le_iff₀ hp).mpr (by linarith))
    (by rw [← mul_div_assoc, div_le_iff₀ hp]; linarith)
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub (M : ℝ), mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne'] at h'
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold budget
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  apply le_of_mul_le_mul_left _ kp
  linarith only [h', hd', congrArg (fun x : ℝ => (k : ℝ) * x) hd']

lemma budget_max {M e : ℕ} (hM : 0 < M) (he : e ≤ M) (n : ℕ) :
    budget M e n ≤ M * (1/2 - F n 1) := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  have he' : (e : ℝ) ≤ M := by exact_mod_cast he
  have h := secant n 2 (u := (e : ℝ)/M) (t := 1)
    ((div_le_iff₀ hp).mpr (by linarith)) le_rfl (by norm_num)
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub (M : ℝ), mul_div_cancel₀ _ hp.ne'] at h'
  norm_num at h'
  unfold budget
  linarith

lemma rational_eq : 1/2 - F 15 1 = 53306658400739/150117385017600 := by
  rw [endpoint]
  norm_num [Finset.sum_range_succ]

lemma rational : 1/2 - F 15 1 < 3551/10000 := by
  rw [rational_eq]
  norm_num

lemma basel {M i : ℕ} (hi : ∀ n, (i : ℝ) ≤ M * (1/2 - F n 1)) :
    (i : ℝ) ≤ (M : ℝ)*(2 - Real.pi^2/6) := by
  have h := hasSum_zeta_two.tendsto_sum_nat
  apply ge_of_tendsto ((tendsto_const_nhds (x := (M : ℝ))).mul
    ((tendsto_const_nhds (x := (2 : ℝ))).sub h))
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine (hi k).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M))
  rw [endpoint]
  linarith [show (0 : ℝ) ≤ 1 / (k + 2 : ℝ) by positivity,
    show (0 : ℝ) ≤ 1 / (2 * (k + 2 : ℝ)^2) by positivity]

end Truncation

open Truncation in
/-- A decreasing count and a local path bound give both global estimates for
the same path. The choice of path is independent of the truncation index. -/
theorem potential_bound {α : Type*} (M : ℕ) (hM : 0 < M) (count : α → ℕ)
    (b : α) (Path : α → α → ℕ → Prop) (allowed : α → Prop)
    (hrefl : ∀ a, Path a a 0)
    (htrans : ∀ a c d i j, Path a c i → Path c d j → Path a d (i+j))
    (hmax : ∀ a, allowed a → count a ≤ M)
    (hzero : ∀ a, allowed a → count a = 0 → a = b)
    (hstep : ∀ a, allowed a → 0 < count a → ∃ (k : ℕ) (c : α),
      2 ≤ k ∧ 2*k*count a ≤ 4*M ∧ allowed c ∧ count c + 2*k = count a ∧ Path a c (k-1))
    (a : α) (ha : allowed a) :
    ∃ i, Path a b i ∧ 10000*i < 3551*M ∧ (i : ℝ) ≤ (M : ℝ)*(2 - Real.pi^2/6) := by
  have aux : ∀ m a, allowed a → count a = m →
      ∃ i, Path a b i ∧ ∀ n, (i : ℝ) ≤ budget M (count a) n := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a ha he
      by_cases h : count a = 0
      · refine ⟨0, by rw [hzero a ha h]; exact hrefl _, ?_⟩
        simp [h, budget, F_zero]
      obtain ⟨k, c, hk, hg, hc, hd, hp⟩ := hstep a ha (Nat.pos_of_ne_zero h)
      obtain ⟨i, hi, ht⟩ := ih (count c) (by omega) c hc rfl
      refine ⟨k-1+i, htrans _ _ _ _ _ hp hi, fun n => ?_⟩
      rw [Nat.cast_add]
      exact (add_le_add_right (ht n) _).trans (budget_step hM (hmax a ha) hk hg hd n)
  obtain ⟨i, hi, ht⟩ := aux _ a ha rfl
  have hb (n : ℕ) := (ht n).trans (budget_max hM (hmax a ha) n)
  refine ⟨i, hi, ?_, basel hb⟩
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  have h := (hb 15).trans_lt (mul_lt_mul_of_pos_left rational hp)
  have h' : 10000*(i : ℝ) < 3551*M := by linarith
  exact_mod_cast h'

end
end Brualdi
