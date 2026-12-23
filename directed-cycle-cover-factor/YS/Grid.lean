module

public import YS.Rounding
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # The game on a grid

Laws on `{0, 1/r, …, 1}`, given by probability vectors on `Fin (r + 1)`. The quantity `up r p t` is
`P(Δ ≥ t / r - 1)`. -/

namespace YusterSharp

open Finset
open scoped Classical

/-- `P(Δ ≥ (t - r) / r)` for two independent samples of a law on the grid. -/
noncomputable def up (r : ℕ) (p : Fin (r + 1) → ℝ) (t : ℕ) : ℝ :=
  ∑ s, ∑ s', p s * p s' * if s.1 + t ≤ s'.1 + r then 1 else 0

/-- Feasibility of the constraints `P(Δ ≥ e) ≥ 1 - c (1 + e)` for `e = (t - r) / r`,
`1 ≤ t ≤ 2 r`, by a finite mixture of laws on the grid. -/
def AdmGrid (r : ℕ) (c : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (q : I → ℝ) (p : I → Fin (r + 1) → ℝ),
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ (∀ i s, 0 ≤ p i s) ∧ (∀ i, ∑ s, p i s = 1) ∧
    ∀ t : Fin (2 * r), 1 - c * ((t.1 + 1 : ℕ) / r) ≤ ∑ i, q i * up r (p i) (t.1 + 1)

lemma up_nonneg {r : ℕ} {p : Fin (r + 1) → ℝ} (h0 : ∀ s, 0 ≤ p s) (t : ℕ) : 0 ≤ up r p t :=
  sum_nonneg fun s _ => sum_nonneg fun t _ => mul_nonneg (mul_nonneg (h0 _) (h0 _))
    (by split_ifs <;> norm_num)

lemma up_le_one {r : ℕ} {p : Fin (r + 1) → ℝ} (h0 : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1) (t : ℕ) :
    up r p t ≤ 1 := by
  calc _ ≤ ∑ s, ∑ t, p s * p t := sum_le_sum fun s _ => sum_le_sum fun t _ =>
        mul_le_of_le_one_right (mul_nonneg (h0 _) (h0 _)) (by split_ifs <;> norm_num)
    _ = 1 := by rw [← sum_mul_sum, h1, one_mul]

/-! ## From the grid to all real thresholds -/

/-- Shrinking a grid law towards `0` gives all real constraints. -/
theorem AdmGrid.admFin {r : ℕ} {c η : ℝ} (h : AdmGrid r c) (hr : 0 < r) (hc : 1 / 2 ≤ c)
    (h0 : 0 < η) (h1 : η < 1) : AdmFin (c * (1 / (1 - η) + 1 / (r * η))) := by
  obtain ⟨I, _, q, p, hq0, hq1, hp0, hp1, h⟩ := h
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hη : 0 < 1 - η := by linarith
  refine ⟨I, Fin (r + 1), inferInstance, inferInstance, q, p, fun s => (1 - η) * (s.1 / r),
    hq0, hq1, hp0, hp1, fun s => ⟨by positivity, ?_⟩, fun e he => ?_⟩
  · have : (s.1 : ℝ) / r ≤ 1 := by
      rw [div_le_one hr0]; exact_mod_cast Nat.lt_succ_iff.1 s.2
    nlinarith
  have hpos : 0 ≤ (1 / (1 - η) + 1 / (r * η)) := by positivity
  rcases lt_or_ge (1 + e) η with hsmall | hbig
  · have hz : ∀ i, lowProb (fun s : Fin (r + 1) => (1 - η) * (s.1 / r)) (p i) e = 0 := by
      intro i
      refine sum_eq_zero fun s _ => sum_eq_zero fun t _ => ?_
      rw [ite_eq_right, mul_zero]
      have h2 : (s.1 : ℝ) / r ≤ 1 := by
        rw [div_le_one hr0]; exact_mod_cast Nat.lt_succ_iff.1 s.2
      have h3 : 0 ≤ (t.1 : ℝ) / r := by positivity
      rw [not_le]
      nlinarith
    simp only [hz, mul_zero, sum_const_zero]
    exact mul_nonneg (mul_nonneg (by linarith) hpos) (by linarith)
  obtain ⟨T, hT⟩ : ∃ T, T = ⌊r * (1 + e / (1 - η))⌋₊ := ⟨_, rfl⟩
  have hTlt : r * (1 + e / (1 - η)) < T + 1 := hT ▸ Nat.lt_floor_add_one _
  have hE : 1 + e / (1 - η) ≤ (1 + e) * (1 / (1 - η)) := by
    rw [mul_one_div, ← sub_nonneg]
    have : (1 + e) / (1 - η) - (1 + e / (1 - η)) = η / (1 - η) := by field_simp; ring
    rw [this]; positivity
  have hE0 : 0 ≤ (1 + e) * (1 / (1 - η)) := mul_nonneg (by linarith) (by positivity)
  have hTle : (T : ℝ) ≤ r * ((1 + e) * (1 / (1 - η))) := by
    have h2 := Nat.floor_le (mul_nonneg hr0.le hE0)
    refine le_trans ?_ h2
    rw [hT]
    exact_mod_cast Nat.floor_le_floor (mul_le_mul_of_nonneg_left hE hr0.le)
  have hsum : ∀ i, lowProb (fun s : Fin (r + 1) => (1 - η) * (s.1 / r)) (p i) e ≤
      1 - up r (p i) (T + 1) := by
    intro i
    have h2 : 1 - up r (p i) (T + 1) = ∑ s, ∑ t, (p i s * p i t -
        p i s * p i t * if s.1 + (T + 1) ≤ t.1 + r then 1 else 0) := by
      simp only [sum_sub_distrib]
      rw [← sum_mul_sum, hp1, one_mul, up]
    rw [h2]
    refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
    have h3 := mul_nonneg (hp0 i s) (hp0 i t)
    by_cases h4 : s.1 + (T + 1) ≤ t.1 + r
    · have h5 : ¬ (1 - η) * ((t.1 : ℝ) / r) - (1 - η) * (s.1 / r) ≤ e := by
        rw [not_le, ← mul_sub, ← sub_div, mul_div_assoc', lt_div_iff₀ hr0]
        have h6 : (s.1 : ℝ) + (T + 1) ≤ t.1 + r := by exact_mod_cast h4
        have h7 : r * (e / (1 - η)) < t.1 - s.1 := by linarith
        have h8 := mul_lt_mul_of_pos_left h7 hη
        calc e * r = (1 - η) * (r * (e / (1 - η))) := by field_simp
          _ < _ := h8
      simp [h4, h5]
    · simp only [h4, ite_false, mul_zero, sub_zero]
      exact mul_le_of_le_one_right h3 (by split_ifs <;> norm_num)
  have hinv : 1 / (r : ℝ) ≤ (1 + e) * (1 / (r * η)) := by
    calc 1 / (r : ℝ) = η * (1 / (r * η)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hbig (by positivity)
  rcases lt_or_ge T (2 * r) with hT2 | hT2
  · have h2 := h ⟨T, hT2⟩
    calc _ ≤ ∑ i, q i * (1 - up r (p i) (T + 1)) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsum i) (hq0 i)
      _ = 1 - ∑ i, q i * up r (p i) (T + 1) := by
          simp only [mul_sub, mul_one, sum_sub_distrib, hq1]
      _ ≤ c * ((T + 1 : ℕ) / r) := by simp only at h2; linarith
      _ ≤ c * ((1 + e) * (1 / (1 - η)) + (1 + e) * (1 / (r * η))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          push_cast
          rw [add_div]
          refine add_le_add ?_ hinv
          rw [div_le_iff₀ hr0, mul_comm]; exact hTle
      _ = _ := by ring
  · have h2 : (2 * r : ℝ) ≤ T := by exact_mod_cast hT2
    have h3 : 2 ≤ (1 + e) * (1 / (1 - η)) := by
      refine le_of_mul_le_mul_left ?_ hr0
      linarith
    calc _ ≤ ∑ i, q i * 1 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((hsum i).trans (by linarith [up_nonneg (hp0 i) (T + 1)])) (hq0 i)
      _ = 1 := by simp [hq1]
      _ ≤ c * ((1 + e) * (1 / (1 - η))) := by nlinarith
      _ ≤ c * ((1 + e) * (1 / (1 - η)) + (1 + e) * (1 / (r * η))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have : 0 < 1 / (r : ℝ) := by positivity
          linarith
      _ = _ := by ring

/-- If the grid game is feasible for `c` on every grid, then every larger constant is
admissible. -/
theorem admFin_of_grid {c c' : ℝ} (hc : 1 / 2 ≤ c) (hcc : c < c') (h : ∀ r, 0 < r → AdmGrid r c) :
    ∃ c'' ≤ c', AdmFin c'' := by
  obtain ⟨n, hn⟩ := exists_nat_ge (3 * c / (c' - c) + 2)
  have hd : 0 < c' - c := by linarith
  have h3 : 0 ≤ 3 * c / (c' - c) := by have : 0 ≤ c := by linarith
                                       positivity
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn' : 0 < n := by exact_mod_cast hn0
  refine ⟨_, ?_, (h (n ^ 2) (by positivity)).admFin (η := 1 / n) (by positivity) hc (by positivity)
    (by rw [div_lt_one hn0]; linarith)⟩
  have h4 : 1 / (1 - 1 / (n : ℝ)) ≤ 1 + 2 / n := by
    have h6 : 1 - 1 / (n : ℝ) = (n - 1) / n := by field_simp
    have h7 : (0 : ℝ) < n - 1 := by linarith
    rw [h6, one_div_div, div_le_iff₀ h7]
    have : (1 + 2 / (n : ℝ)) * (n - 1) = n + (1 - 2 / n) := by field_simp; ring
    rw [this]
    have : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hn2
    linarith
  have h5 : 1 / (((n ^ 2 : ℕ) : ℝ) * (1 / n)) = 1 / n := by push_cast; field_simp
  rw [h5]
  have h6 : 3 * c / n ≤ c' - c := by
    rw [div_le_iff₀ hn0, mul_comm (c' - c), ← div_le_iff₀ hd]; linarith
  calc _ ≤ c * (1 + 2 / n + 1 / n) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = c + 3 * c / n := by ring
    _ ≤ _ := by linarith

/-! ## Separation -/

/-- Probability vectors on the grid. -/
def simplex (r : ℕ) : Set (Fin (r + 1) → ℝ) := {p | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1}

/-- The constraint vector of a law on the grid. -/
noncomputable def gridVec (r : ℕ) (p : Fin (r + 1) → ℝ) : Fin (2 * r) → ℝ :=
  fun t => up r p (t.1 + 1)

/-- Closed convex hull of the constraint vectors. -/
noncomputable def hull (r : ℕ) : Set (Fin (2 * r) → ℝ) :=
  closure (convexHull ℝ (gridVec r '' simplex r))

lemma convex_hull (r : ℕ) : Convex ℝ (hull r) := (convex_convexHull ℝ _).closure

lemma gridVec_mem {r : ℕ} {p : Fin (r + 1) → ℝ} (hp : p ∈ simplex r) :
    gridVec r p ∈ hull r := subset_closure (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)

lemma hull_compact (r : ℕ) : IsCompact (hull r) := by
  refine (isCompact_Icc (a := (0 : Fin (2 * r) → ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
    (closure_minimal (convexHull_min ?_ (convex_Icc _ _)) isClosed_Icc)
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨fun t => up_nonneg hp.1 _, fun t => up_le_one hp.1 hp.2 _⟩

lemma admGrid_of_mem {r : ℕ} (hr : 0 < r) {c c' : ℝ} (hcc : c < c') {y : Fin (2 * r) → ℝ}
    (hy : y ∈ hull r) (h : ∀ t, 1 - c * ((t.1 + 1 : ℕ) / r) ≤ y t) : AdmGrid r c' := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hd : 0 < (c' - c) * (1 / r) := mul_pos (by linarith) (by positivity)
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 hy _ hd
  obtain ⟨I, _, q, v, hq0, hq1, hv, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hz
  choose p hp hpv using hv
  refine ⟨I, inferInstance, q, p, hq0, hq1, fun i => (hp i).1, fun i => (hp i).2, fun t => ?_⟩
  have h1 := (dist_le_pi_dist y (∑ i, q i • v i) t).trans_lt hyz
  rw [Real.dist_eq] at h1
  have h2 : (∑ i, q i • v i) t = ∑ i, q i * up r (p i) (t.1 + 1) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hpv, gridVec]
  rw [h2] at h1
  have h3 := (abs_lt.1 h1).2
  have h4 : (1 : ℝ) / r ≤ (t.1 + 1 : ℕ) / r := by
    gcongr; push_cast; linarith [(Nat.cast_nonneg t.1 : (0 : ℝ) ≤ t.1)]
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ c' - c)
  linarith [h t]

/-- **Separation.** If the grid game is infeasible, some nonnegative combination of the
constraints fails for every law on the grid. -/
theorem separation {r : ℕ} (hr : 0 < r) {c c' : ℝ} (hcc : c < c') (h : ¬ AdmGrid r c') :
    ∃ (w : Fin (2 * r) → ℝ) (γ : ℝ), 0 < γ ∧ (∀ t, 0 ≤ w t) ∧ ∀ p : Fin (r + 1) → ℝ,
      (∀ s, 0 ≤ p s) → ∑ s, p s = 1 → ∑ t, w t * up r p (t.1 + 1) + γ ≤
        ∑ t, w t * (1 - c * ((t.1 + 1 : ℕ) / r)) := by
  let b : Fin (2 * r) → ℝ := fun t => 1 - c * ((t.1 + 1 : ℕ) / r)
  obtain ⟨f, u, v, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed (convex_hull r)
    (hull_compact r) (convex_Ici b) isClosed_Ici
    (Set.disjoint_left.2 fun y hy hb => h (admGrid_of_mem hr hcc hy hb))
  have hf : ∀ y : Fin (2 * r) → ℝ, f y = ∑ t, f (Pi.single t 1) * y t := by
    intro y
    have := LinearMap.pi_apply_eq_sum_univ (f : (Fin (2 * r) → ℝ) →ₗ[ℝ] ℝ) y
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_comm]
    congr 2
    ext s
    simp [Pi.single_apply, eq_comm]
  refine ⟨fun t => f (Pi.single t 1), v - u, by linarith, fun t => ?_, fun p hp0 hp1 => ?_⟩
  · by_contra hcon
    push Not at hcon
    have h4 := h3 (b + ((v - f b) / f (Pi.single t 1)) • Pi.single t 1) (by
      have h5 := h3 b (Set.self_mem_Ici)
      have : 0 ≤ (v - f b) / f (Pi.single t 1) := div_nonneg_of_nonpos (by linarith) hcon.le
      intro s
      have h6 : 0 ≤ (Pi.single t 1 : Fin (2 * r) → ℝ) s := by
        by_cases hs : s = t
        · subst hs; simp
        · simp [hs]
      simpa using mul_nonneg this h6)
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hcon.ne] at h4
    linarith
  · have h4 := h1 _ (gridVec_mem (r := r) (p := p) ⟨hp0, hp1⟩)
    have h5 := h3 b Set.self_mem_Ici
    rw [hf] at h4 h5
    simp only [gridVec, b] at h4 h5
    linarith

end YusterSharp
