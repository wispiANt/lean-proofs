module

public import EvenHulls.TriangleSeven

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle
open Real Finset

def tab : ℕ → ℝ
  | 1 | 7 => 0.38268
  | 2 | 6 => 0.7071
  | 3 | 5 => 0.92387
  | 4 => 1
  | _ => 0

lemma tab_bound {i : ℕ} (hi : i < 8) : tab i ≤ sin (i * (π/8)) := by
  have hl : 1.41421 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hu : √2 ≤ 1.41422 := le_of_sq_le_sq (by rw [sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  have h₁ : 0.38268 ≤ sin (π/8) := by
    rw [sin_pi_div_eight]
    have hh : 0.76536 ≤ √(2 - √2) :=
      (le_sqrt (by norm_num) (by linarith)).2 (by linarith)
    linarith
  have h₂ : 0.7071 ≤ sin (2*(π/8)) := by
    rw [show 2*(π/8) = π/4 by ring, sin_pi_div_four]
    linarith
  have h₃ : 0.92387 ≤ sin (3*(π/8)) := by
    rw [show 3*(π/8) = π/2-π/8 by ring, sin_pi_div_two_sub, cos_pi_div_eight]
    have hh : 1.84774 ≤ √(2 + √2) :=
      (le_sqrt (by norm_num) (by positivity)).2 (by linarith)
    linarith
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [tab]
  · rw [← sin_pi_div_eight]; linarith
  · linarith
  · linarith
  · rw [show 4*(π/8)=π/2 by ring, sin_pi_div_two]
  · rw [show 5*(π/8)=π-3*(π/8) by ring,sin_pi_sub]; linarith
  · rw [show 6*(π/8)=π-2*(π/8) by ring,sin_pi_sub]; linarith
  · rw [show 7*(π/8)=π-π/8 by ring,sin_pi_sub]; linarith

lemma tab_diff (i j : Fin 8) :
    tab (j.val-i.val + (i.val-j.val)) ≤ |sin (((j.val : ℝ) - i.val) * (π/8))| := by
  rcases le_total i.val j.val with h|h
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    have hh := tab_bound (show j.val-i.val < 8 by omega)
    rw [Nat.cast_sub h] at hh
    exact hh.trans (le_abs_self _)
  rw [Nat.sub_eq_zero_of_le h, zero_add, ← neg_sub (i.val:ℝ), neg_mul,sin_neg,abs_neg]
  have hh := tab_bound (show i.val-j.val < 8 by omega)
  rw [Nat.cast_sub h] at hh
  exact hh.trans (le_abs_self _)

lemma tab_template {C R : ℝ} {s : ℕ} (c : Fin 8 → ℕ) (hc : (∑ i, c i) = s)
    (h : 1.73206*((s:ℝ)^2/12 + R*s) ≤ (s:ℝ)/2 +
      C^2 * ((∑ i, ∑ j, (c i : ℝ)*c j*tab (j.val-i.val + (i.val-j.val))) / 4) +
      ∑ i, (c i:ℝ)*(tab i.val/2)) : Template C R s := by
  refine ⟨8,c,hc,h.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))) ?_)⟩
  · unfold pairScore
    norm_num only [Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (tab_diff i j) (by positivity)
  unfold projIdeal ideal
  norm_num only [Nat.cast_ofNat]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (tab_bound i.isLt) (by norm_num)) (by positivity)

theorem use_8 {m s : ℕ} (hm : 8 ≤ m) (h : Template 0.98054 0.50993 s) :
    Comparison m s := by
  have h' : (8:ℝ) ≤ m := by exact_mod_cast hm
  exact template_bound (by omega) (d := 0.196875) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) h

set_option maxHeartbeats 1000000

lemma oct_template_7 (q : ℕ) : Template 0.98054 0.50993 (7*q+7) := by
  apply tab_template ![0,q+1,q+1,q+1,q+1,q+1,q+1,q+1]
  · simp [Fin.sum_univ_succ]
    omega
  norm_num [Fin.sum_univ_succ,tab]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

lemma oct_template_8 (q : ℕ) : Template 0.98463 0.50781 (7*q+8) := by
  apply tab_template ![0,q+1,q+1,q+1,q+2,q+1,q+1,q+1]
  · simp [Fin.sum_univ_succ]
    omega
  norm_num [Fin.sum_univ_succ,tab]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

lemma oct_template_9 (q : ℕ) : Template 0.98463 0.50781 (7*q+9) := by
  apply tab_template ![0,q+1,q+2,q+1,q+1,q+1,q+2,q+1]
  · simp [Fin.sum_univ_succ]
    omega
  norm_num [Fin.sum_univ_succ,tab]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

lemma oct_template_10 (q : ℕ) : Template 0.98054 0.50993 (7*q+10) := by
  apply tab_template ![0,q+1,q+2,q+1,q+2,q+1,q+1,q+2]
  · simp [Fin.sum_univ_succ]
    omega
  norm_num [Fin.sum_univ_succ,tab]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

lemma oct_template_11 (q : ℕ) : Template 0.98054 0.50993 (7*q+11) := by
  apply tab_template ![0,q+2,q+1,q+2,q+1,q+2,q+1,q+2]
  · simp [Fin.sum_univ_succ]
    omega
  norm_num [Fin.sum_univ_succ,tab]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

lemma oct_template_12 (q : ℕ) : Template 0.98054 0.50993 (7*q+12) := by
  apply tab_template ![0,q+2,q+1,q+2,q+2,q+1,q+2,q+2]
  · simp [Fin.sum_univ_succ]
    omega
  norm_num [Fin.sum_univ_succ,tab]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

lemma oct_template_13 (q : ℕ) : Template 0.98054 0.50993 (7*q+13) := by
  apply tab_template ![0,q+2,q+2,q+2,q+1,q+2,q+2,q+2]
  · simp [Fin.sum_univ_succ]
    omega
  norm_num [Fin.sum_univ_succ,tab]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

lemma oct_template_15 (q : ℕ) : Template 0.98054 0.50993 (7*q+15) := by
  apply tab_template ![0,q+2,q+2,q+2,q+3,q+2,q+2,q+2]
  · simp [Fin.sum_univ_succ]
    omega
  norm_num [Fin.sum_univ_succ,tab]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]

lemma oct_template_16 (q : ℕ) : Template 0.98054 0.50993 (7*q+16) := by
  apply tab_template ![0,q+2,q+3,q+2,q+2,q+2,q+3,q+2]
  · simp [Fin.sum_univ_succ]
    omega
  norm_num [Fin.sum_univ_succ,tab]
  linarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q:ℝ)]
lemma comparison_ge_ten {m s : ℕ} (hm : 8 ≤ m) (hs : 10 ≤ s) : Comparison m s := by
  apply use_8 hm
  let q := (s-10)/7
  have h : s=7*q+10 ∨ s=7*q+11 ∨ s=7*q+12 ∨ s=7*q+13 ∨ s=7*q+14 ∨ s=7*q+15 ∨ s=7*q+16 := by
    unfold q
    omega
  rcases h with h|h|h|h|h|h|h <;> rw [h]
  · exact oct_template_10 _
  · exact oct_template_11 _
  · exact oct_template_12 _
  · exact oct_template_13 _
  · rw [show 7*q+14=7*(q+1)+7 by omega]
    exact oct_template_7 _
  · exact oct_template_15 _
  · exact oct_template_16 _

def covered (m s : ℕ) : Prop :=
  (20 ≤ m ∧ 3 ≤ s) ∨ (12 ≤ m ∧ 4 ≤ s) ∨ (10 ≤ m ∧ 5 ≤ s) ∨
  (9 ≤ m ∧ 6 ≤ s) ∨ (8 ≤ m ∧ (s = 7 ∨ 10 ≤ s)) ∨ (m = 6 ∧ 5 ≤ s)

theorem comparison {m s : ℕ} (h : covered m s) : Comparison m s := by
  unfold covered at h
  by_cases h₆ : m=6
  · subst m
    exact Six.dodecagon_bound (by omega)
  have hs : s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ 10 ≤ s := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hs
  · exact use_20 (by omega) template_three
  · exact use_12 (by omega) template_four
  · exact use_10 (by omega) (template_10_5 0)
  · exact use_9 (by omega) template_six
  · exact use_8 (by omega) (oct_template_7 0)
  · exact use_9 (by omega) (oct_template_8 0)
  · exact use_9 (by omega) (oct_template_9 0)
  · exact comparison_ge_ten (by omega) hs
theorem triangle_comparison {a b c m : ℕ} (h : covered m (a+b+c))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : Point → ℝ} {t : ℝ}
    (hf : ∀ u, ∃ p ∈ cell m (radius m) 0 t, f u ≤ det u p)
    {x y z : Point} (hx : dot x x = (a:ℝ)^2) (hy : dot y y = (b:ℝ)^2)
    (hz : dot z z = (c:ℝ)^2) :
    ∃ q ∈ scores m (a+b+c), det (x-y) (y-z) / 2 + f (x-y) + f (y-z) + f (z-x) ≤
      base m * ↑(a+b+c) + q := by
  obtain ⟨q,hq,hq'⟩ := comparison h
  unfold covered at h
  exact ⟨q,hq,(integral_bound (by omega) ha hb hc hf hx hy hz).trans hq'⟩

end EvenHulls.Triangle
