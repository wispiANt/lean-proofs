module

public import FixedProof.Locate.Lemma54
public import FixedProof.Locate.Best

@[expose] public section

/-!
# Lemma 55: the weights of the best tilt

For a centred unit vector `a` and `λ ≥ 0` with `∑ (−u/n − λ a)₊ ≤ T` (`tilt_sum_le`):
`w⁻ = (−u/n − λ a)₊ + const` with sum `T`, `w⁺ = w⁻ + u/n + λ a` with sum `T + u`, both `≥ 0`.
The normalised weights `f = (n/T) w⁻`, `w = (n/(T+u)) w⁺` satisfy `Wt`, and `⟨a, vbar⟩` is computed.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {n : ℕ}

/-- the positive part -/
noncomputable def mpart (n : ℕ) (u l : ℝ) (a : Fin n → ℝ) (x : Fin n) : ℝ := max (-(u / n) - l * a x) 0

/-- hole weights `w⁻` -/
noncomputable def wm (n : ℕ) (T u l : ℝ) (a : Fin n → ℝ) (x : Fin n) : ℝ := mpart n u l a x + (T - ∑ y, mpart n u l a y) / n

/-- repeat weights `w⁺` -/
noncomputable def wp (n : ℕ) (T u l : ℝ) (a : Fin n → ℝ) (x : Fin n) : ℝ := wm n T u l a x + u / n + l * a x

section
variable {T u l : ℝ} {a : Fin n → ℝ}

lemma mpart_nonneg (x : Fin n) : 0 ≤ mpart n u l a x := le_max_right _ _

lemma mpart_le (hu : 0 ≤ u) (hl : 0 ≤ l) (x : Fin n) : mpart n u l a x ≤ l * |a x| := by
  unfold mpart
  have : 0 ≤ u / n := by positivity
  refine max_le ?_ (by positivity)
  have := neg_abs_le (a x)
  nlinarith

lemma wm_nonneg (hT : ∑ y, mpart n u l a y ≤ T) (x : Fin n) : 0 ≤ wm n T u l a x := by
  unfold wm; have := mpart_nonneg (n := n) (u := u) (l := l) (a := a) x
  have : 0 ≤ (T - ∑ y, mpart n u l a y) / n := div_nonneg (by linarith) (Nat.cast_nonneg _)
  linarith

lemma wp_nonneg (hT : ∑ y, mpart n u l a y ≤ T) (x : Fin n) : 0 ≤ wp n T u l a x := by
  unfold wp wm
  have h1 : -(u / n) - l * a x ≤ mpart n u l a x := le_max_left _ _
  have : 0 ≤ (T - ∑ y, mpart n u l a y) / n := div_nonneg (by linarith) (Nat.cast_nonneg _)
  linarith

lemma sum_wm (hn : 0 < n) : ∑ x, wm n T u l a x = T := by
  unfold wm; rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp; ring

lemma sum_wp (hn : 0 < n) (ha : ∑ x, a x = 0) : ∑ x, wp n T u l a x = T + u := by
  unfold wp; rw [sum_add_distrib, sum_add_distrib, sum_wm hn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ha]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp; ring

/-- variance below the second moment -/
lemma sum_sub_mean_sq (hn : 0 < n) (m : Fin n → ℝ) : ∑ x, (m x - (∑ y, m y) / n) ^ 2 ≤ ∑ x, m x ^ 2 := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : ∑ x, (m x - (∑ y, m y) / n) ^ 2 = ∑ x, m x ^ 2 - (∑ y, m y) ^ 2 / n := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, ← mul_sum]
    field_simp; ring
  rw [this]; have : 0 ≤ (∑ y, m y) ^ 2 / n := by positivity
  linarith

lemma wm_dev (hn : 0 < n) (x : Fin n) : wm n T u l a x - T / n = mpart n u l a x - (∑ y, mpart n u l a y) / n := by
  unfold wm; ring

lemma sum_mpart_sq (hu : 0 ≤ u) (hl : 0 ≤ l) (ha : ∑ x, a x ^ 2 = 1) : ∑ x, mpart n u l a x ^ 2 ≤ l ^ 2 := by
  calc ∑ x, mpart n u l a x ^ 2 ≤ ∑ x, (l * |a x|) ^ 2 := sum_le_sum fun x _ => pow_le_pow_left₀ (mpart_nonneg x) (mpart_le hu hl x) 2
    _ = l ^ 2 := by simp only [mul_pow, sq_abs, ← mul_sum, ha, mul_one]

lemma wm_var (hn : 0 < n) (hu : 0 ≤ u) (hl : 0 ≤ l) (ha : ∑ x, a x ^ 2 = 1) : ∑ x, (wm n T u l a x - T / n) ^ 2 ≤ l ^ 2 := by
  simp only [wm_dev hn]; exact (sum_sub_mean_sq hn _).trans (sum_mpart_sq hu hl ha)

lemma wp_var (hn : 0 < n) (hu : 0 ≤ u) (hl : 0 ≤ l) (ha : ∑ x, a x ^ 2 = 1) : ∑ x, (wp n T u l a x - (T + u) / n) ^ 2 ≤ 4 * l ^ 2 := by
  have e : ∀ x, wp n T u l a x - (T + u) / n = (wm n T u l a x - T / n) + l * a x := fun x => by unfold wp; ring
  simp only [e]
  have h1 := wm_var (T := T) hn hu hl ha
  calc ∑ x, ((wm n T u l a x - T / n) + l * a x) ^ 2 ≤ ∑ x, (2 * (wm n T u l a x - T / n) ^ 2 + 2 * (l * a x) ^ 2) :=
        sum_le_sum fun x _ => by nlinarith [sq_nonneg (wm n T u l a x - T / n - l * a x)]
    _ = 2 * ∑ x, (wm n T u l a x - T / n) ^ 2 + 2 * l ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]; simp only [mul_pow, ← mul_sum, ha, mul_one]
    _ ≤ 4 * l ^ 2 := by linarith

lemma wm_le (hu : 0 ≤ u) (hl : 0 ≤ l) (hT0 : 0 ≤ T) {τ : ℝ} (hτ : ∀ x, |a x| ≤ τ) (x : Fin n) : wm n T u l a x ≤ l * τ + T / n := by
  unfold wm
  have h1 := (mpart_le (a := a) hu hl x).trans (mul_le_mul_of_nonneg_left (hτ x) hl)
  have h2 : (T - ∑ y, mpart n u l a y) / n ≤ T / n := div_le_div_of_nonneg_right (by linarith [sum_nonneg fun y (_ : y ∈ univ) => mpart_nonneg (n := n) (u := u) (l := l) (a := a) y]) (Nat.cast_nonneg _)
  linarith

lemma wp_le (hu : 0 ≤ u) (hl : 0 ≤ l) (hT0 : 0 ≤ T) {τ : ℝ} (hτ : ∀ x, |a x| ≤ τ) (x : Fin n) : wp n T u l a x ≤ 2 * (l * τ) + (T + u) / n := by
  unfold wp
  have := wm_le (T := T) hu hl hT0 hτ x
  have : l * a x ≤ l * τ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hτ x)) hl
  have : (T + u) / n = T / n + u / n := add_div _ _ _
  linarith

end

/-- normalised hole weights -/
noncomputable def fH (n h g : ℕ) (l : ℝ) (a : Fin n → ℝ) (x : Fin n) : ℝ := n / h * wm n h ((g : ℝ) - h) l a x
/-- normalised repeat weights -/
noncomputable def fR (n h g : ℕ) (l : ℝ) (a : Fin n → ℝ) (x : Fin n) : ℝ := n / g * wp n h ((g : ℝ) - h) l a x

theorem wt_weights {h g : ℕ} (hn : 0 < n) (h0 : 0 < h) (hhg : h ≤ g) (g2 : 2 ≤ g) {a : Fin n → ℝ} {τ l A z : ℝ}
    (s0 : ∑ x, a x = 0) (s1 : ∑ x, a x ^ 2 = 1) (hτ : ∀ x, |a x| ≤ τ) (hl : 0 ≤ l)
    (hT : ∑ y, mpart n ((g : ℝ) - h) l a y ≤ h) (A1 : 1 ≤ A) (z0 : 0 ≤ z) (V : 4 * l ^ 2 ≤ A * z ^ 2)
    (M : 2 * (l * τ) + (g : ℝ) / n ≤ A * z ^ 2) (HG : (h : ℝ) * g / n ≤ A * z ^ 2) :
    Wt n h g (fH n h g l a) (fR n h g l a) A z := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < h := by exact_mod_cast h0
  have gp : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hg' : (h : ℝ) ≤ g := by exact_mod_cast hhg
  have u0 : (0 : ℝ) ≤ (g : ℝ) - h := by linarith
  have τ0 : 0 ≤ τ := (abs_nonneg _).trans (hτ ⟨0, hn⟩)
  have lτ : 0 ≤ l * τ := mul_nonneg hl τ0
  have eu : (h : ℝ) + ((g : ℝ) - h) = g := by ring
  have hgn : (h : ℝ) / n ≤ g / n := div_le_div_of_nonneg_right hg' n0.le
  have ef : ∀ x, (h : ℝ) / n * (fH n h g l a x - 1) = wm n h ((g : ℝ) - h) l a x - h / n := fun x => by unfold fH; field_simp
  have ew : ∀ x, (g : ℝ) / n * (fR n h g l a x - 1) = wp n h ((g : ℝ) - h) l a x - (h + ((g : ℝ) - h)) / n := fun x => by
    unfold fR; rw [eu]; field_simp
  refine ⟨A1, z0, hn, fun x => ?_, fun x => ?_, ?_, ?_, ?_, ?_, fun x => ?_, fun x => ?_, by linarith, by linarith, HG, g2⟩
  · unfold fH; exact mul_nonneg (by positivity) (wm_nonneg hT x)
  · unfold fR; exact mul_nonneg (by positivity) (wp_nonneg hT x)
  · unfold fH; rw [sum_sub_distrib, ← mul_sum, sum_wm hn]; simp; field_simp; ring
  · unfold fR; rw [sum_sub_distrib, ← mul_sum, sum_wp hn s0, eu]; simp; field_simp; ring
  · have : ((h : ℝ) / n) ^ 2 * ∑ x, (fH n h g l a x - 1) ^ 2 = ∑ x, (wm n h ((g : ℝ) - h) l a x - h / n) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [← ef x]; ring
    rw [this]; have := wm_var (T := (h : ℝ)) hn u0 hl s1; nlinarith
  · have : ((g : ℝ) / n) ^ 2 * ∑ x, (fR n h g l a x - 1) ^ 2 = ∑ x, (wp n h ((g : ℝ) - h) l a x - (h + ((g : ℝ) - h)) / n) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [← ew x]; ring
    rw [this]; have := wp_var (T := (h : ℝ)) hn u0 hl s1; linarith
  · have : (h : ℝ) / n * fH n h g l a x = wm n h ((g : ℝ) - h) l a x := by unfold fH; field_simp
    rw [this]; have := wm_le u0 hl hp.le hτ x; linarith
  · have : (g : ℝ) / n * fR n h g l a x = wp n h ((g : ℝ) - h) l a x := by unfold fR; field_simp
    rw [this]; have := wp_le u0 hl hp.le hτ x; rw [eu] at this; linarith

lemma inner_mpart_abs {u l : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l) {a : Fin n → ℝ} (s1 : ∑ x, a x ^ 2 = 1) : |∑ x, a x * mpart n u l a x| ≤ l := by
  have h1 := sum_mul_le_norm univ (fun x => |a x|) (fun x => mpart n u l a x)
  simp only [sq_abs, s1, Real.sqrt_one, one_mul] at h1
  have h2 : √(∑ x, mpart n u l a x ^ 2) ≤ l := Real.sqrt_le_iff.2 ⟨hl, sum_mpart_sq hu hl s1⟩
  rw [abs_le]; constructor
  · have : ∀ x, -(|a x| * mpart n u l a x) ≤ a x * mpart n u l a x := fun x => by
      have := mpart_nonneg (n := n) (u := u) (l := l) (a := a) x; nlinarith [neg_abs_le (a x)]
    have := sum_le_sum fun x (_ : x ∈ univ) => this x
    rw [sum_neg_distrib] at this; linarith
  · have : ∀ x, a x * mpart n u l a x ≤ |a x| * mpart n u l a x := fun x =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (mpart_nonneg x)
    have := sum_le_sum fun x (_ : x ∈ univ) => this x
    linarith

/-- the linear term of Lemma 54 for the weights of the best tilt -/
theorem inner_vbar {r d h g : ℕ} (hr : 0 < r) (hn : 0 < n) (h0 : 0 < h) (hhg : h ≤ g) (hd0 : 0 < d) (hdn : d < n)
    (hrd : r * d + h = n + g) {a : Fin n → ℝ} {l : ℝ} (s0 : ∑ x, a x = 0) (s1 : ∑ x, a x ^ 2 = 1) (hl : 0 ≤ l) :
    (n : ℝ) ^ 2 * l / (r * d * (n - d)) - 3 * n * ((g : ℝ) - h) * l / (r * d * (n - d)) ≤
      ∑ x, a x * vbar r n d h g (fH n h g l a) (fR n h g l a) x := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < h := by exact_mod_cast h0
  have gp : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd0
  have nd : ((n - d : ℕ) : ℝ) = n - d := by push_cast [hdn.le]; ring
  have nd0 : (0 : ℝ) < n - d := by have : (d : ℝ) < n := by exact_mod_cast hdn
                                   linarith
  have hrd' : (r : ℝ) * d + h = n + g := by exact_mod_cast hrd
  have hg' : (h : ℝ) ≤ g := by exact_mod_cast hhg
  set Q := ∑ x, a x * mpart n ((g : ℝ) - h) l a x with hQ
  have hQa := inner_mpart_abs (u := (g : ℝ) - h) (by linarith) hl s1
  rw [← hQ] at hQa
  have e1 : ∑ x, a x * wm n h ((g : ℝ) - h) l a x = Q := by
    unfold wm; simp only [mul_add, sum_add_distrib, ← sum_mul, s0, zero_mul, add_zero]; rfl
  have e2 : ∑ x, a x * wp n h ((g : ℝ) - h) l a x = Q + l := by
    have : ∀ x, a x * wp n h ((g : ℝ) - h) l a x = a x * wm n h ((g : ℝ) - h) l a x + ((g : ℝ) - h) / n * a x + l * a x ^ 2 := fun x => by
      unfold wp; ring
    simp only [this, sum_add_distrib, ← mul_sum, e1, s0, s1]; ring
  have e3 : ∑ x, a x * vbar r n d h g (fH n h g l a) (fR n h g l a) x =
      (2 * g / (r * d) - ((r : ℝ) - 2) * g / (r * (n - d))) * (n / g) * (Q + l) - h / (n - d) * (n / h) * Q := by
    unfold vbar fH fR; rw [nd]
    simp only [mul_sub, sum_sub_distrib, mul_one, ← sum_mul, s0, zero_mul, sub_zero]
    rw [← e2, ← e1, mul_sum, mul_sum]
    congr 1 <;> exact sum_congr rfl fun x _ => by ring
  rw [e3]
  have e4 : (2 * g / (r * d) - ((r : ℝ) - 2) * g / (r * (n - d))) * (n / g) * (Q + l) - h / (n - d) * (n / h) * Q =
      n * ((n - ((g : ℝ) - h)) * l - 2 * ((g : ℝ) - h) * Q) / (r * d * (n - d)) := by
    have : (r : ℝ) * d = n + g - h := by linarith
    field_simp
    linear_combination (-(2 * Q + l)) * hrd'
  rw [e4, ← sub_div, div_le_div_iff_of_pos_right (by positivity)]
  have : 2 * ((g : ℝ) - h) * Q ≤ 2 * ((g : ℝ) - h) * l := mul_le_mul_of_nonneg_left (le_abs_self Q |>.trans hQa) (by linarith)
  nlinarith

end Locate
