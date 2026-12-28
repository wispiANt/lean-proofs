module

public import FixedProof.LastTools.HypTail

@[expose] public section

/-!
# Two-sided comparison of the hypergeometric tail with the normal tail, main estimate
-/

open Finset

set_option linter.unusedSectionVars false

namespace LastTools

/-- The standardised position of `a`. -/
noncomputable def ypos (l s k a : ℕ) : ℝ := ((a : ℝ) - s * (k / l)) / √(bvar l s k)

/-- The bending parameter. -/
noncomputable def bet (μ : ℝ) (l : ℕ) : ℝ := 4 / μ ^ 2 / √l

namespace Bulk

variable {μ : ℝ} {l s k : ℕ} (h : Bulk μ l s k)
include h

lemma q_pos : 0 < √(l : ℝ) := Real.sqrt_pos.2 h.l_pos
lemma sd_pos : 0 < √(bvar l s k) := Real.sqrt_pos.2 h.var_pos
lemma sd_le : √(bvar l s k) ≤ √l := Real.sqrt_le_sqrt h.var_le
lemma le_sd : μ / 2 * √l ≤ √(bvar l s k) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt h.l_pos.le]
  refine le_trans ?_ h.le_var
  have : μ ^ 2 ≤ μ := by nlinarith [h.le_one, h.pos]
  have := mul_le_mul_of_nonneg_right this h.l_pos.le
  linarith

lemma bet_pos : 0 < bet μ l := by have := h.pos; have := h.q_pos; unfold bet; positivity

lemma step_le : 1 / √(bvar l s k) ≤ bet μ l := by
  have hμ := h.pos
  have hq := h.q_pos
  calc _ ≤ 1 / (μ / 2 * √l) := one_div_le_one_div_of_le (by positivity) h.le_sd
    _ = 2 / μ / √l := by field_simp
    _ ≤ _ := by
        unfold bet
        refine div_le_div_of_nonneg_right ?_ hq.le
        rw [div_le_div_iff₀ hμ (by positivity)]
        nlinarith [h.le_one, mul_nonneg hμ.le (by linarith [h.le_one] : 0 ≤ 1 - μ)]

lemma ypos_succ (a : ℕ) : ypos l s k (a + 1) = ypos l s k a + 1 / √(bvar l s k) := by
  unfold ypos; push_cast; ring

lemma ypos_add (a n : ℕ) : ypos l s k (a + n) = ypos l s k a + n * (1 / √(bvar l s k)) := by
  unfold ypos; push_cast; ring

lemma err_bound {y : ℝ} : 4 / μ ^ 2 * (1 + (√(bvar l s k) * y) ^ 2 / l) / l ≤
    1 / √(bvar l s k) * bet μ l * (1 + y ^ 2) := by
  have hl := h.l_pos
  have hμ := h.pos
  have hq := h.q_pos
  have hs := h.sd_pos
  have h1 : (√(bvar l s k) * y) ^ 2 / l ≤ y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h.var_pos.le, div_le_iff₀ hl, mul_comm]
    exact mul_le_mul_of_nonneg_left h.var_le (sq_nonneg _)
  have h2 : 4 / μ ^ 2 / l ≤ 1 / √(bvar l s k) * bet μ l := by
    have : (4 : ℝ) / μ ^ 2 / l = 1 / √l * bet μ l := by
      unfold bet
      have := Real.mul_self_sqrt hl.le
      rw [div_mul_div_comm, one_mul, this]
    rw [this]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hs h.sd_le) h.bet_pos.le
  calc _ = 4 / μ ^ 2 / l * (1 + (√(bvar l s k) * y) ^ 2 / l) := by ring
    _ ≤ _ := mul_le_mul h2 (by linarith) (by positivity) (by have := h.bet_pos; positivity)

lemma grid_le (a : ℕ) (hy : 0 ≤ ypos l s k a) : hyp l k s (a + 1) ≤
    Real.exp (-(ypos l s k a * (1 / √(bvar l s k))) +
      1 / √(bvar l s k) * bet μ l * (1 + ypos l s k a ^ 2)) * hyp l k s a := by
  have hs := h.sd_pos
  set y := ypos l s k a with hyd
  have hx : √(bvar l s k) * y = a - s * (k / l) := by rw [hyd, ypos]; field_simp
  refine (h.ratio_le a hx (by positivity)).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 ?_) (hyp_nonneg _ _ _ _))
  have e : √(bvar l s k) * y / bvar l s k = y * (1 / √(bvar l s k)) := by
    nth_rewrite 2 [← Real.mul_self_sqrt h.var_pos.le]; field_simp
  rw [e]; linarith [h.err_bound (y := y)]

lemma le_grid (a : ℕ) (hy : 0 ≤ ypos l s k a) (hy1 : ypos l s k a ≤ μ / 2 * √l) :
    Real.exp (-(ypos l s k a * (1 / √(bvar l s k))) -
      1 / √(bvar l s k) * bet μ l * (1 + ypos l s k a ^ 2)) * hyp l k s a ≤ hyp l k s (a + 1) := by
  have hs := h.sd_pos
  set y := ypos l s k a with hyd
  have hx : √(bvar l s k) * y = a - s * (k / l) := by rw [hyd, ypos]; field_simp
  have hx1 : √(bvar l s k) * y ≤ μ * l / 2 := by
    calc _ ≤ √l * (μ / 2 * √l) := mul_le_mul h.sd_le hy1 hy h.q_pos.le
      _ = μ / 2 * (√l * √l) := by ring
      _ = _ := by rw [Real.mul_self_sqrt h.l_pos.le]; ring
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hyp_nonneg _ _ _ _)).trans
    (h.le_ratio a hx (by positivity) hx1)
  have e : √(bvar l s k) * y / bvar l s k = y * (1 / √(bvar l s k)) := by
    nth_rewrite 2 [← Real.mul_self_sqrt h.var_pos.le]; field_simp
  rw [e]; linarith [h.err_bound (y := y)]

/-- Atoms on the window are positive. -/
lemma hyp_pos (a : ℕ) (hy : 0 ≤ ypos l s k a) (hy1 : ypos l s k a ≤ μ / 2 * √l) :
    0 < hyp l k s a := by
  have hs := h.sd_pos
  have hl := h.l_pos
  have hx : √(bvar l s k) * ypos l s k a = a - s * (k / l) := by rw [ypos]; field_simp
  have hx1 : √(bvar l s k) * ypos l s k a ≤ μ * l / 2 := by
    calc _ ≤ √l * (μ / 2 * √l) := mul_le_mul h.sd_le hy1 hy h.q_pos.le
      _ = μ / 2 * (√l * √l) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hl.le]; ring
  have hx0 : 0 ≤ √(bvar l s k) * ypos l s k a := by positivity
  rw [hx] at hx1 hx0
  have hml := h.ml_pos
  have e3 : ((l : ℝ) - s) * (k / l) - (a - s * (k / l)) = k - a := by field_simp; ring
  have h1 : a ≤ k := by
    have : (a : ℝ) ≤ k := by linarith [h.a1]
    exact_mod_cast this
  have h2 : a ≤ s := by
    have : (a : ℝ) ≤ s := by linarith [h.a2]
    exact_mod_cast this
  have h3 : s - a ≤ l - k := by
    have e4 : ((l : ℝ) - s) * (1 - k / l) = l - k - s + s * (k / l) := by field_simp; ring
    have : (s : ℝ) + k ≤ l + a := by linarith [h.a4]
    have : s + k ≤ l + a := by exact_mod_cast this
    omega
  have h4 := h.hs
  unfold hyp
  rw [ite_eq_left h2]
  have := Nat.choose_pos h1
  have := Nat.choose_pos h3
  have := Nat.choose_pos h4
  positivity

lemma hT_split {a N : ℕ} (hN : ∀ n ≤ N, a + n ≤ s) {m : ℕ} (hm : m ≤ N) :
    hT l k s (a + m) = ∑ n ∈ Icc m N, hyp l k s (a + n) + hT l k s (a + N + 1) := by
  have h0 := hN N le_rfl
  have e : ∑ n ∈ Icc m N, hyp l k s (a + n) = ∑ b ∈ Icc (a + m) (a + N), hyp l k s b := by
    rw [← map_add_left_Icc, sum_map]; rfl
  rw [e, hT, hT]
  have h1 : ∀ x y, Icc x y = Ico x (y + 1) := fun x y => by
    ext; simp only [mem_Icc, mem_Ico]; omega
  rw [h1, h1, h1, sum_Ico_consecutive _ (by omega) (by omega)]

/-- The window: `N` steps from the centre `a₀`, reaching `μ²/64·√l` in standardised units. -/
lemma window (hL : Large μ √l) : ∃ N : ℕ,
    let a := ⌈(s : ℝ) * (k / l)⌉₊
    0 ≤ ypos l s k a ∧ ypos l s k a ≤ 1 / √(bvar l s k) ∧
    (∀ n ≤ N, ypos l s k (a + n) + 1 / √(bvar l s k) ≤ μ ^ 2 / 64 * √l) ∧
    μ ^ 2 / 64 * √l / 2 ≤ ypos l s k (a + N + 1) := by
  set η := 1 / √(bvar l s k) with hη
  have hs := h.sd_pos
  have hη0 : 0 < η := by positivity
  set a := ⌈(s : ℝ) * (k / l)⌉₊ with ha
  have h0 : 0 ≤ (s : ℝ) * (k / l) := by positivity
  have y0 : 0 ≤ ypos l s k a := div_nonneg (by linarith [Nat.le_ceil ((s : ℝ) * (k / l))]) hs.le
  have y1 : ypos l s k a ≤ η :=
    div_le_div_of_nonneg_right (by linarith [Nat.ceil_lt_add_one h0]) hs.le
  have hβ : η ≤ μ ^ 2 / 64 * √l / 4 := h.step_le.trans hL.l2
  set R := μ ^ 2 / 64 * √l with hR
  refine ⟨⌊(R - ypos l s k a - η) / η⌋₊, y0, y1, ?_, ?_⟩
  · intro n hn
    have h1 : (n : ℝ) ≤ (R - ypos l s k a - η) / η :=
      (Nat.le_floor_iff (div_nonneg (by linarith) hη0.le)).1 hn
    rw [le_div_iff₀ hη0] at h1
    rw [h.ypos_add, ← hη]; linarith
  · have h1 := Nat.lt_floor_add_one ((R - ypos l s k a - η) / η)
    rw [div_lt_iff₀ hη0] at h1
    rw [add_assoc, h.ypos_add, ← hη]; push_cast; linarith

end Bulk

end LastTools
