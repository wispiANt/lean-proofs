module

public import Joined.LastTools.Normal
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The normal tail: shifts, cells of a slightly bent scale, comparison of tails by likelihood ratios
-/

open Finset

namespace LastTools

/-- The upper tail of the standard normal law. -/
noncomputable def Psi (t : ℝ) : ℝ := 1 - Phi t

lemma Psi_pos (t : ℝ) : 0 < Psi t := by unfold Psi; linarith [Phi_lt_one t]
lemma Psi_lt_one (t : ℝ) : Psi t < 1 := by unfold Psi; linarith [Phi_pos t]
lemma Psi_neg (t : ℝ) : Psi (-t) = Phi t := by unfold Psi; rw [Phi_neg]; ring
lemma Psi_anti {s t : ℝ} (h : s ≤ t) : Psi t ≤ Psi s := by
  unfold Psi; linarith [strictMono_Phi.monotone h]
lemma le_of_Psi_le {s t : ℝ} (h : Psi t ≤ Psi s) : s ≤ t :=
  strictMono_Phi.le_iff_le.1 (by unfold Psi at h; linarith)
lemma Psi_zero : Psi 0 = 1 / 2 := by unfold Psi; rw [Phi_zero]; norm_num

lemma phi_exp (x : ℝ) : phi x = phi 0 * Real.exp (-(x ^ 2 / 2)) := by
  unfold phi; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero]
  rw [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring]; ring

lemma Psi_le_phi {t : ℝ} (ht : 0 ≤ t) : Psi t ≤ 1.26 * phi t := by
  have h1 := ratio_mono (neg_nonpos.2 ht)
  rw [ratio_neg] at h1
  have := (div_le_iff₀ (phi_pos t)).1 (h1.trans ratio_zero_lt.le)
  exact this

lemma Psi_le_exp {t : ℝ} (ht : 0 ≤ t) : Psi t ≤ Real.exp (-(t ^ 2 / 2)) := by
  have h1 := Psi_le_phi ht
  rw [phi_exp] at h1
  have h2 := phi_zero_lt
  have h3 := Real.exp_pos (-(t ^ 2 / 2))
  nlinarith

lemma le_Psi {t : ℝ} (_ht : 0 ≤ t) : 0.1 * Real.exp (-t ^ 2) ≤ Psi t := by
  have h0 := phi_zero_gt
  have key : ∀ t : ℝ, 1 ≤ t → 0.1 * Real.exp (-t ^ 2) ≤ Psi t ∧ 0.1 ≤ Psi 1 := by
    intro t ht
    have m := fun t => mills_lower t
    have a1 : 0.1 ≤ Psi 1 := by
      have h := m 1
      rw [phi_exp] at h
      have h2 : (0.6 : ℝ) ≤ Real.exp (-(1 ^ 2 / 2)) := by
        have := Real.add_one_le_exp (-(1 ^ 2 / 2 : ℝ))
        have h3 : (0.6 : ℝ) ^ 2 ≤ Real.exp (-(1 ^ 2 / 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]
          have := Real.exp_neg_one_gt_d9
          norm_num at this ⊢; linarith
        exact le_of_sq_le_sq h3 (Real.exp_pos _).le
      unfold Psi; norm_num at h h0 h2 ⊢; nlinarith
    refine ⟨?_, a1⟩
    have h := m t
    have ht0 : 0 < t := by linarith
    have h1 : t ≤ Real.exp (t ^ 2 / 2) := by
      have := Real.add_one_le_exp (t ^ 2 / 2); nlinarith [sq_nonneg (t - 1)]
    have e : phi t * Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2) = phi t * Real.exp (-(t ^ 2 / 2)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h2 : phi t = phi 0 * Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2) := by
      rw [phi_exp, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [h2] at h
    have h3 := Real.exp_pos (-t ^ 2)
    have h4 : t * (phi 0 * t * Real.exp (-t ^ 2)) ≤ (1 + t ^ 2) * Psi t := by
      refine le_trans ?_ h
      have := phi_pos 0
      gcongr
    have h5 := Psi_pos t
    have h6 : (1 + t ^ 2) * Psi t ≤ 2 * t ^ 2 * Psi t :=
      mul_le_mul_of_nonneg_right (by nlinarith) h5.le
    have h7 : phi 0 * Real.exp (-t ^ 2) ≤ 2 * Psi t := by
      have : t ^ 2 * (phi 0 * Real.exp (-t ^ 2)) ≤ t ^ 2 * (2 * Psi t) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    norm_num at h0 ⊢; nlinarith
  rcases le_total t 1 with h | h
  · have h1 : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have := (key 1 le_rfl).2
    linarith [Psi_anti h]
  · exact (key t h).1

/-- A shift to the left by `δ` increases the tail by a factor `1 + δ/20`. -/
lemma Psi_shift {t δ : ℝ} (ht : -1 ≤ t) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (1 + δ / 20) * Psi t ≤ Psi (t - δ) := by
  have hφ : ∀ u, t - δ ≤ u → u ≤ t → 1 / 20 * Psi t ≤ phi u := by
    intro u hu hut
    have hP := Psi_anti hut
    rcases le_total 0 u with h | h
    · have := Psi_le_phi h; linarith [phi_pos u]
    · have h2 : phi 2 ≤ phi u := by
        rw [phi_exp 2, phi_exp u]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (phi_pos 0).le
        nlinarith
      have h3 : 0.05 ≤ phi 2 := by
        rw [phi_exp]
        have h4 : (0.13 : ℝ) ≤ Real.exp (-(2 ^ 2 / 2)) := by
          have := Real.exp_neg_one_gt_d9
          rw [show (-(2 ^ 2 / 2) : ℝ) = (2 : ℕ) * (-1) by norm_num, Real.exp_nat_mul]
          nlinarith
        have := phi_zero_gt
        norm_num at this h4 ⊢; nlinarith
      linarith [Psi_lt_one t]
  have := (convex_Icc (t - δ) t).mul_sub_le_image_sub_of_le_deriv (f := Phi)
    continuous_Phi.continuousOn (fun x _ => (hasDerivAt_Phi x).differentiableAt.differentiableWithinAt)
    (C := 1 / 20 * Psi t) (fun x hx => by
      rw [interior_Icc] at hx; rw [(hasDerivAt_Phi x).deriv]; exact hφ x hx.1.le hx.2.le)
    (t - δ) ⟨le_rfl, by linarith⟩ t ⟨by linarith, le_rfl⟩ (by linarith)
  unfold Psi at *; linarith

/-- The bent scales. -/
def bendL (β t : ℝ) : ℝ := t - β * (10 + t ^ 2)
/-- The bent scales. -/
def bendU (β t : ℝ) : ℝ := t + β * (10 + t ^ 2)

lemma hasDerivAt_bendL (β t : ℝ) : HasDerivAt (bendL β) (1 - 2 * β * t) t := by
  refine ((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).const_add 10).const_mul β)).congr_deriv ?_
  norm_num; ring

lemma hasDerivAt_bendU (β t : ℝ) : HasDerivAt (bendU β) (1 + 2 * β * t) t := by
  refine ((hasDerivAt_id t).add (((hasDerivAt_pow 2 t).const_add 10).const_mul β)).congr_deriv ?_
  norm_num; ring

/-- Comparison of two neighbouring cells from a pointwise comparison of the densities. -/
lemma cell_compare {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t) {y η r : ℝ} (hη : 0 ≤ η)
    (hp : ∀ t, y ≤ t → t ≤ y + η → r * (phi (h t) * h' t) ≤ phi (h (t + η)) * h' (t + η)) :
    r * (Phi (h (y + η)) - Phi (h y)) ≤ Phi (h (y + 2 * η)) - Phi (h (y + η)) := by
  have hF : ∀ t, HasDerivAt (fun t => Phi (h (t + η)) - r * Phi (h t))
      (phi (h (t + η)) * h' (t + η) - r * (phi (h t) * h' t)) t := fun t => by
    have h1 := (hasDerivAt_Phi (h (t + η))).comp t ((hd (t + η)).comp_add_const t η)
    exact h1.sub (((hasDerivAt_Phi (h t)).comp t (hd t)).const_mul r)
  have := (convex_Icc y (y + η)).mul_sub_le_image_sub_of_le_deriv
    (f := fun t => Phi (h (t + η)) - r * Phi (h t))
    (fun t _ => (hF t).continuousAt.continuousWithinAt)
    (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    (C := 0) (fun t ht => by
      rw [interior_Icc] at ht; rw [(hF t).deriv]; linarith [hp t ht.1.le ht.2.le])
    y ⟨le_rfl, by linarith⟩ (y + η) ⟨by linarith, le_rfl⟩ (by linarith)
  rw [show y + 2 * η = y + η + η by ring]
  linarith

lemma cell_compare' {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t) {y η r : ℝ} (hη : 0 ≤ η)
    (hp : ∀ t, y ≤ t → t ≤ y + η → phi (h (t + η)) * h' (t + η) ≤ r * (phi (h t) * h' t)) :
    Phi (h (y + 2 * η)) - Phi (h (y + η)) ≤ r * (Phi (h (y + η)) - Phi (h y)) := by
  have hF : ∀ t, HasDerivAt (fun t => r * Phi (h t) - Phi (h (t + η)))
      (r * (phi (h t) * h' t) - phi (h (t + η)) * h' (t + η)) t := fun t => by
    have h1 := (hasDerivAt_Phi (h (t + η))).comp t ((hd (t + η)).comp_add_const t η)
    exact (((hasDerivAt_Phi (h t)).comp t (hd t)).const_mul r).sub h1
  have := (convex_Icc y (y + η)).mul_sub_le_image_sub_of_le_deriv
    (f := fun t => r * Phi (h t) - Phi (h (t + η)))
    (fun t _ => (hF t).continuousAt.continuousWithinAt)
    (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    (C := 0) (fun t ht => by
      rw [interior_Icc] at ht; rw [(hF t).deriv]; linarith [hp t ht.1.le ht.2.le])
    y ⟨le_rfl, by linarith⟩ (y + η) ⟨by linarith, le_rfl⟩ (by linarith)
  rw [show y + 2 * η = y + η + η by ring]
  linarith

/-- Cells of the scale `bendL` decay slower than `exp (-yη + ηβ(1+y²))`. -/
lemma cell_lower {y η β : ℝ} (hy : 0 ≤ y) (hη : 0 < η) (hηβ : η ≤ β) (hβ : β ≤ 1 / 4)
    (hyβ : β * (y + 2 * η) ≤ 1 / 16) :
    Real.exp (-(y * η) + η * β * (1 + y ^ 2)) * (Phi (bendL β (y + η)) - Phi (bendL β y)) ≤
      Phi (bendL β (y + 2 * η)) - Phi (bendL β (y + η)) := by
  have hβ0 : 0 < β := hη.trans_le hηβ
  refine cell_compare (hasDerivAt_bendL β) hη.le fun t h1 h2 => ?_
  have ht0 : 0 ≤ t := hy.trans h1
  have b1 : β * t ≤ 1 / 16 := by nlinarith
  have b2 : β * η ≤ 1 / 16 := by nlinarith
  have hv : 7 / 8 ≤ 1 - 2 * β * t := by linarith
  have s1 : (1 - 2 * β * t) * Real.exp (-(4 * β * η)) ≤ 1 - 2 * β * (t + η) := by
    have h3 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -(4 * β * η)) (by
      rw [abs_neg, abs_of_nonneg (by positivity)]; linarith))
    have h4 : 0 ≤ β * η := by positivity
    nlinarith [h3.2, mul_le_mul_of_nonneg_left b2 h4,
      mul_le_mul_of_nonneg_left h3.2 (by linarith : 0 ≤ 1 - 2 * β * t)]
  have s2 : -(y * η) + η * β * (1 + y ^ 2) - bendL β t ^ 2 / 2 ≤
      -(4 * β * η) - bendL β (t + η) ^ 2 / 2 := by
    set τ := t + η / 2 with hτ
    have hτ0 : 0 ≤ τ := by positivity
    have hw : 2 * β * τ ≤ 1 / 8 := by rw [hτ]; nlinarith
    have e : bendL β (t + η) ^ 2 / 2 - bendL β t ^ 2 / 2 =
        η * ((1 - 2 * β * τ) * (τ - β * (10 + τ ^ 2 + η ^ 2 / 4))) := by
      rw [hτ]; unfold bendL; ring
    have m : (1 - 2 * β * τ) * (τ - β * (10 + τ ^ 2 + η ^ 2 / 4)) ≤
        τ - 2 * β * τ ^ 2 - 7 / 8 * (β * (10 + τ ^ 2)) := by
      have q1 : 0 ≤ β * (10 + τ ^ 2 + η ^ 2 / 4) := by positivity
      have q2 := mul_le_mul_of_nonneg_right hw q1
      have q3 : 0 ≤ β * η ^ 2 := by positivity
      nlinarith
    have m2 : -y + β * (1 + y ^ 2) + 4 * β +
        (1 - 2 * β * τ) * (τ - β * (10 + τ ^ 2 + η ^ 2 / 4)) ≤ 0 := by
      have q1 : τ ≤ y + 3 / 2 * β := by rw [hτ]; linarith
      have q2 : β * y ^ 2 ≤ β * τ ^ 2 := by
        have : y ≤ τ := by rw [hτ]; linarith
        gcongr
      have q3 : 0 ≤ β * τ ^ 2 := by positivity
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos hη.le m2
    linarith
  rw [phi_exp (bendL β t), phi_exp (bendL β (t + η))]
  have hφ := phi_pos 0
  calc _ = phi 0 * (Real.exp (-(y * η) + η * β * (1 + y ^ 2) - bendL β t ^ 2 / 2) *
        (1 - 2 * β * t)) := by
        rw [show -(y * η) + η * β * (1 + y ^ 2) - bendL β t ^ 2 / 2 =
          (-(y * η) + η * β * (1 + y ^ 2)) + -(bendL β t ^ 2 / 2) by ring,
          Real.exp_add (-(y * η) + η * β * (1 + y ^ 2))]; ring
    _ ≤ phi 0 * (Real.exp (-(4 * β * η) - bendL β (t + η) ^ 2 / 2) * (1 - 2 * β * t)) := by
        have := Real.exp_le_exp.2 s2
        have : 0 ≤ 1 - 2 * β * t := by linarith
        gcongr
    _ = phi 0 * Real.exp (-(bendL β (t + η) ^ 2 / 2)) *
        ((1 - 2 * β * t) * Real.exp (-(4 * β * η))) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s1 (by positivity)

/-- Cells of the scale `bendU` decay faster than `exp (-yη - ηβ(1+y²))`. -/
lemma cell_upper {y η β : ℝ} (hy : 0 ≤ y) (hη : 0 ≤ η) (hβ : 0 ≤ β) :
    Phi (bendU β (y + 2 * η)) - Phi (bendU β (y + η)) ≤
      Real.exp (-(y * η) - η * β * (1 + y ^ 2)) * (Phi (bendU β (y + η)) - Phi (bendU β y)) := by
  refine cell_compare' (hasDerivAt_bendU β) hη fun t h1 h2 => ?_
  have ht0 : 0 ≤ t := hy.trans h1
  have s1 : 1 + 2 * β * (t + η) ≤ (1 + 2 * β * t) * Real.exp (2 * β * η) := by
    have := Real.add_one_le_exp (2 * β * η)
    have h3 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 + 2 * β * t)
    have : 0 ≤ 2 * β * t * (2 * β * η) := by positivity
    linarith
  have s2 : 2 * β * η - bendU β (t + η) ^ 2 / 2 ≤
      -(y * η) - η * β * (1 + y ^ 2) - bendU β t ^ 2 / 2 := by
    set τ := t + η / 2 with hτ
    have hτ0 : 0 ≤ τ := by positivity
    have e : bendU β (t + η) ^ 2 / 2 - bendU β t ^ 2 / 2 =
        η * ((1 + 2 * β * τ) * (τ + β * (10 + τ ^ 2 + η ^ 2 / 4))) := by
      rw [hτ]; unfold bendU; ring
    have m2 : y + β * (1 + y ^ 2) + 2 * β ≤
        (1 + 2 * β * τ) * (τ + β * (10 + τ ^ 2 + η ^ 2 / 4)) := by
      have : y ≤ τ := by rw [hτ]; linarith
      have q2 : β * y ^ 2 ≤ β * τ ^ 2 := by gcongr
      have q3 : 0 ≤ 2 * β * τ * (τ + β * (10 + τ ^ 2 + η ^ 2 / 4)) := by positivity
      have q4 : 0 ≤ β * η ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left m2 hη
    linarith
  rw [phi_exp (bendU β t), phi_exp (bendU β (t + η))]
  have hφ := phi_pos 0
  calc _ ≤ phi 0 * Real.exp (-(bendU β (t + η) ^ 2 / 2)) *
        ((1 + 2 * β * t) * Real.exp (2 * β * η)) := mul_le_mul_of_nonneg_left s1 (by positivity)
    _ = phi 0 * (Real.exp (2 * β * η - bendU β (t + η) ^ 2 / 2) * (1 + 2 * β * t)) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ phi 0 * (Real.exp (-(y * η) - η * β * (1 + y ^ 2) - bendU β t ^ 2 / 2) *
        (1 + 2 * β * t)) := by
        have := Real.exp_le_exp.2 s2
        gcongr
    _ = _ := by rw [sub_eq_add_neg _ (bendU β t ^ 2 / 2), Real.exp_add]; ring

/-- Comparison of tails from monotone likelihood ratios. -/
lemma tail_compare {W g : ℕ → ℝ} {N : ℕ} (hg : ∀ n ≤ N, 0 < g n)
    (h : ∀ n < N, W (n + 1) * g n ≤ W n * g (n + 1)) {m : ℕ} (hm : m ≤ N) :
    (∑ n ∈ Icc m N, W n) * ∑ n ∈ range (N + 1), g n ≤
      (∑ n ∈ range (N + 1), W n) * ∑ n ∈ Icc m N, g n := by
  have cross : ∀ j ≤ N, ∀ i ≤ j, W j * g i ≤ W i * g j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases hi.eq_or_lt with rfl | hi
      · rfl
      have h1 := ih (by omega) i (by omega)
      have h2 := h j (by omega)
      have p := hg j (by omega)
      have h3 : W (j + 1) * g i * g j ≤ W i * g (j + 1) * g j := by
        calc _ = W (j + 1) * g j * g i := by ring
          _ ≤ W j * g (j + 1) * g i := mul_le_mul_of_nonneg_right h2 (hg i (by omega)).le
          _ = W j * g i * g (j + 1) := by ring
          _ ≤ W i * g j * g (j + 1) := mul_le_mul_of_nonneg_right h1 (hg _ hj).le
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 p
  have hs : ∀ f : ℕ → ℝ, ∑ n ∈ range (N + 1), f n = ∑ n ∈ range m, f n + ∑ n ∈ Icc m N, f n := by
    intro f
    have : Icc m N = Ico m (N + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
    rw [this, range_eq_Ico, range_eq_Ico, sum_Ico_consecutive f (Nat.zero_le m) (by omega : m ≤ N + 1)]
  rw [hs, hs]
  have : (∑ n ∈ Icc m N, W n) * ∑ n ∈ range m, g n ≤
      (∑ n ∈ range m, W n) * ∑ n ∈ Icc m N, g n := by
    rw [mul_comm, sum_mul_sum, sum_mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have := cross j (mem_Icc.1 hj).2 i ((mem_range.1 hi).le.trans (mem_Icc.1 hj).1)
    linarith
  linarith

end LastTools
