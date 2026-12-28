module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.MeanValue
public import Joined.LastTools.Normal

@[expose] public section

/-!
# Exchangeable pairs on finite weighted spaces: Lemma K

`ExPair s p W W' V lam`: `(W, W')` is an exchangeable pair on the finite space `s` with weights `p`,
`E[W - W' | W] = lam W` and `E[(W - W')² | W] = 2 lam E[V | W]`.
-/

open Finset Set

namespace LastTools

/-- Quadratic Taylor bound from a Lipschitz bound for the derivative at one point. -/
lemma taylor_lip {P P' : ℝ → ℝ} (hP : ∀ x, HasDerivAt P (P' x) x) {w c : ℝ}
    (hc : ∀ u, |P' u - P' w| ≤ c * |u - w|) (u : ℝ) :
    |P u - P w - (u - w) * P' w| ≤ c * (u - w) ^ 2 / 2 := by
  set f : ℝ → ℝ := fun t => P (w + t * (u - w)) - P w - t * (u - w) * P' w with hf
  have hd : ∀ t, HasDerivAt f ((u - w) * (P' (w + t * (u - w)) - P' w)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => w + t * (u - w)) (u - w) t := by
      refine (((hasDerivAt_id t).mul_const (u - w)).const_add w).congr_deriv (one_mul _)
    have h2 := (hP (w + t * (u - w))).comp t h1
    have h3 : HasDerivAt (fun t : ℝ => t * (u - w) * P' w) ((u - w) * P' w) t := by
      refine (((hasDerivAt_id t).mul_const (u - w)).mul_const (P' w)).congr_deriv (by ring)
    exact ((h2.sub_const (P w)).sub h3).congr_deriv (by ring)
  have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c * (u - w) ^ 2 * t ^ 2 / 2) (c * (u - w) ^ 2 * t) t := by
    intro t
    refine (((hasDerivAt_pow 2 t).const_mul (c * (u - w) ^ 2)).div_const 2).congr_deriv ?_
    norm_num; ring
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (f := f)
    (f' := fun t => (u - w) * (P' (w + t * (u - w)) - P' w))
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    (B := fun t => c * (u - w) ^ 2 * t ^ 2 / 2) (B' := fun t => c * (u - w) ^ 2 * t)
    (by simp [hf]) hB (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hc (w + t * (u - w))
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (u - w))
      calc _ ≤ _ := h2
        _ = c * |u - w| ^ 2 * t := by ring
        _ = _ := by rw [sq_abs]) (right_mem_Icc.2 zero_le_one)
  simpa [hf, Real.norm_eq_abs] using this

lemma stein_lip (z x y : ℝ) : |stein z x - stein z y| ≤ |x - y| := by
  have h1 : ∀ x ∈ Iic z, ∀ y ∈ Iic z, |stein z y - stein z x| ≤ 1 * |y - x| := by
    intro x hx y hy
    refine (convex_Iic z).norm_image_sub_le_of_norm_hasDerivWithin_le (f := stein z)
      (f' := fun u => u * stein z u + (if u ≤ z then 1 else 0) - Phi z) (fun u hu => ?_)
      (fun u _ => stein_deriv_le z u) hx hy
    have h := (hasDerivAt_stein z u).hasDerivWithinAt (s := Iic z) |>.add
      (hasDerivWithinAt_id u (Iic z))
    refine (h.congr (fun v hv => ?_) ?_).congr_deriv ?_
    · simp [min_eq_left (show v ≤ z from hv)]
    · simp [min_eq_left (show u ≤ z from hu)]
    · rw [ite_eq_left (show u ≤ z from hu)]; ring
  have h2 : ∀ x ∈ Ici z, ∀ y ∈ Ici z, |stein z y - stein z x| ≤ 1 * |y - x| := by
    intro x hx y hy
    refine (convex_Ici z).norm_image_sub_le_of_norm_hasDerivWithin_le (f := stein z)
      (f' := fun u => u * stein z u - Phi z) (fun u hu => ?_) (fun u hu => ?_) hx hy
    · have h := ((hasDerivAt_stein z u).hasDerivWithinAt (s := Ici z)).add_const z
      refine h.congr (fun v hv => ?_) ?_
      · simp [min_eq_right (show z ≤ v from hv)]
      · simp [min_eq_right (show z ≤ u from hu)]
    · rcases (show z ≤ u from hu).eq_or_lt with h | h
      · -- at `u = z` the right derivative is `z f(z) - Φ(z)`
        subst h
        have e : z * stein z z - Phi z = -(Phi z * (1 + -z * ratio (-z))) := by
          rw [stein_of_ge le_rfl]; ring
        have h1 := ratio_deriv_nonneg (-z)
        have h0 := Phi_pos z
        have h3 : Phi z * (1 + -z * ratio (-z)) = Phi z - z * Phi z * (1 - Phi z) / phi z := by
          rw [ratio_neg]; ring
        rw [Real.norm_eq_abs, e, abs_neg, abs_of_nonneg (mul_nonneg h0.le h1), h3]
        have h4 := mills_neg z
        have h5 := phi_pos z
        have h6 := Phi_lt_one z
        have h7 : -(z * Phi z * (1 - Phi z) / phi z) ≤ 1 - Phi z := by
          rw [← neg_div, div_le_iff₀ h5]; nlinarith
        linarith
      · have := stein_deriv_le z u
        rwa [ite_eq_right (not_le.2 h), add_zero] at this
  rcases le_total x z with hx | hx <;> rcases le_total y z with hy | hy
  · simpa using h1 y hy x hx
  · have a := h1 z (mem_Iic.2 le_rfl) x hx
    have b := h2 y hy z (mem_Ici.2 le_rfl)
    have := abs_sub_le (stein z x) (stein z z) (stein z y)
    rw [one_mul, abs_of_nonpos (by linarith : x - z ≤ 0)] at a
    rw [one_mul, abs_of_nonpos (by linarith : z - y ≤ 0)] at b
    rw [abs_of_nonpos (by linarith : x - y ≤ 0)]; linarith
  · have a := h2 z (mem_Ici.2 le_rfl) x hx
    have b := h1 y hy z (mem_Iic.2 le_rfl)
    have := abs_sub_le (stein z x) (stein z z) (stein z y)
    rw [one_mul, abs_of_nonneg (by linarith : 0 ≤ x - z)] at a
    rw [one_mul, abs_of_nonneg (by linarith : 0 ≤ z - y)] at b
    rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]; linarith
  · simpa using h2 y hy x hx

/-- First-order expansion of the Stein solution. -/
lemma stein_expand (z w u : ℝ) :
    |stein z w - stein z u - (w - u) * (w * stein z w + (if w ≤ z then 1 else 0) - Phi z)| ≤
      (|w| + 1.26) * (w - u) ^ 2 / 2 + |w - u| * (if |w - z| ≤ |w - u| then 1 else 0) := by
  have h1 := taylor_lip (hasDerivAt_stein z) (w := w) (c := |w| + 1.26) (fun v => by
    have e : v * stein z v - Phi z - (w * stein z w - Phi z) =
        (v - w) * stein z v + w * (stein z v - stein z w) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (stein_nonneg z v)]
    have a := mul_le_mul_of_nonneg_left (stein_le z v) (abs_nonneg (v - w))
    have b := mul_le_mul_of_nonneg_left (stein_lip z v w) (abs_nonneg w)
    linarith) u
  have h2 : |min w z - min u z - (w - u) * (if w ≤ z then 1 else 0)| ≤
      |w - u| * (if |w - z| ≤ |w - u| then 1 else 0) := by
    by_cases hw : w ≤ z
    · rw [ite_eq_left hw, min_eq_left hw]
      rcases le_total u z with hu | hu
      · rw [min_eq_left hu]
        have : w - u - (w - u) * 1 = 0 := by ring
        rw [this, abs_zero]; positivity
      · rw [min_eq_right hu, abs_of_nonpos (by linarith : w - u ≤ 0),
          abs_of_nonpos (by linarith : w - z ≤ 0), ite_eq_left (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
    · push Not at hw
      rw [ite_eq_right (not_le.2 hw), min_eq_right hw.le]
      rcases le_total u z with hu | hu
      · rw [min_eq_left hu, abs_of_nonneg (by linarith : 0 ≤ w - u),
          abs_of_nonneg (by linarith : 0 ≤ w - z), ite_eq_left (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right hu]
        have : z - z - (w - u) * 0 = 0 := by ring
        rw [this, abs_zero]; positivity
  have e : stein z w - stein z u - (w - u) * (w * stein z w + (if w ≤ z then 1 else 0) - Phi z) =
      -((stein z u - min u z) - (stein z w - min w z) - (u - w) * (w * stein z w - Phi z)) +
        (min w z - min u z - (w - u) * (if w ≤ z then 1 else 0)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ h2)
  rw [abs_neg]
  refine h1.trans_eq ?_
  ring

variable {Ω : Type*}

/-- An exchangeable pair `(W, W')` on a finite weighted space, with regression constant `lam` and conditional
quadratic variation `2 lam V`. -/
structure ExPair (s : Finset Ω) (p W W' V : Ω → ℝ) (lam : ℝ) : Prop where
  nonneg : ∀ ω ∈ s, 0 ≤ p ω
  sum_one : ∑ ω ∈ s, p ω = 1
  lam_pos : 0 < lam
  symm : ∀ F : ℝ → ℝ → ℝ, ∑ ω ∈ s, p ω * F (W ω) (W' ω) = ∑ ω ∈ s, p ω * F (W' ω) (W ω)
  lin : ∀ h : ℝ → ℝ, ∑ ω ∈ s, p ω * ((W ω - W' ω) * h (W ω)) = lam * ∑ ω ∈ s, p ω * (W ω * h (W ω))
  quad : ∀ h : ℝ → ℝ, ∑ ω ∈ s, p ω * ((W ω - W' ω) ^ 2 * h (W ω)) =
    2 * lam * ∑ ω ∈ s, p ω * (V ω * h (W ω))

namespace ExPair

variable {s : Finset Ω} {p W W' V : Ω → ℝ} {lam : ℝ}

/-- The Stein identity (K0). -/
lemma stein_id (h : ExPair s p W W' V lam) (f : ℝ → ℝ) :
    ∑ ω ∈ s, p ω * ((W ω - W' ω) * (f (W ω) - f (W' ω))) =
      2 * lam * ∑ ω ∈ s, p ω * (W ω * f (W ω)) := by
  have h1 := h.symm fun a b => (a - b) * f b
  have h2 := h.lin f
  have e : ∀ ω ∈ s, p ω * ((W ω - W' ω) * (f (W ω) - f (W' ω))) =
      p ω * ((W ω - W' ω) * f (W ω)) - p ω * ((W ω - W' ω) * f (W' ω)) := fun ω _ => by ring
  have e2 : ∑ ω ∈ s, p ω * ((W' ω - W ω) * f (W ω)) = -∑ ω ∈ s, p ω * ((W ω - W' ω) * f (W ω)) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun ω _ => by ring
  rw [sum_congr rfl e, sum_sub_distrib, h1, e2, h2]; ring

lemma mean_V (h : ExPair s p W W' V lam) :
    ∑ ω ∈ s, p ω * V ω = ∑ ω ∈ s, p ω * W ω ^ 2 := by
  have h1 := h.stein_id id
  have h2 := h.quad fun _ => 1
  have h0 := h.lam_pos
  simp only [id, mul_one] at h1 h2
  have e : ∀ ω ∈ s, p ω * ((W ω - W' ω) * (W ω - W' ω)) = p ω * (W ω - W' ω) ^ 2 :=
    fun ω _ => by ring
  rw [sum_congr rfl e, h2] at h1
  have := mul_left_cancel₀ (by positivity) h1
  rw [this]; exact sum_congr rfl fun ω _ => by ring

/-- Cauchy–Schwarz on the weighted space. -/
lemma cs (h : ExPair s p W W' V lam) (F G : Ω → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∑ ω ∈ s, p ω * F ω ^ 2 ≤ a ^ 2) (hG : ∑ ω ∈ s, p ω * G ω ^ 2 ≤ b ^ 2) :
    ∑ ω ∈ s, p ω * (|F ω| * |G ω|) ≤ a * b := by
  have h1 := sum_mul_sq_le_sq_mul_sq s (fun ω => √(p ω) * |F ω|) (fun ω => √(p ω) * |G ω|)
  have e1 : ∀ ω ∈ s, √(p ω) * |F ω| * (√(p ω) * |G ω|) = p ω * (|F ω| * |G ω|) := fun ω hω => by
    have := Real.mul_self_sqrt (h.nonneg ω hω)
    linear_combination (|F ω| * |G ω|) * this
  have e2 : ∀ F : Ω → ℝ, ∀ ω ∈ s, (√(p ω) * |F ω|) ^ 2 = p ω * F ω ^ 2 := fun F ω hω => by
    rw [mul_pow, Real.sq_sqrt (h.nonneg ω hω), sq_abs]
  rw [sum_congr rfl e1, sum_congr rfl (e2 F), sum_congr rfl (e2 G)] at h1
  have h2 : ∀ F : Ω → ℝ, 0 ≤ ∑ ω ∈ s, p ω * F ω ^ 2 := fun F =>
    sum_nonneg fun ω hω => mul_nonneg (h.nonneg ω hω) (sq_nonneg _)
  refine abs_le_of_sq_le_sq' (h1.trans ?_) (mul_nonneg ha hb) |>.2
  rw [mul_pow]
  exact mul_le_mul hF hG (h2 G) (sq_nonneg a)

lemma cs_one (h : ExPair s p W W' V lam) (F : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hF : ∑ ω ∈ s, p ω * F ω ^ 2 ≤ a ^ 2) : ∑ ω ∈ s, p ω * |F ω| ≤ a := by
  have := h.cs F (fun _ => 1) ha zero_le_one hF (by simp [h.sum_one])
  simpa using this

/-- **Lemma K (a).** -/
theorem small_ball (h : ExPair s p W W' V lam) (h1 : ∑ ω ∈ s, p ω * W ω ^ 2 = 1) {δ R : ℝ}
    (hδ : ∀ ω ∈ s, |W ω - W' ω| ≤ δ) (hR0 : 0 ≤ R)
    (hR : ∑ ω ∈ s, p ω * (V ω - 1) ^ 2 ≤ R ^ 2) {a b : ℝ} (hab : a ≤ b) :
    ∑ ω ∈ s, p ω * (if a ≤ W ω ∧ W ω ≤ b then 1 else 0) ≤ (b - a) / 2 + δ + R := by
  have hl := h.lam_pos
  have hδ0 : 0 ≤ δ := by
    by_contra hc
    have : s = ∅ := eq_empty_of_forall_notMem fun ω hω => hc ((abs_nonneg _).trans (hδ ω hω))
    have := h.sum_one; simp_all
  set c : ℝ := (b - a) / 2 + δ with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  set f : ℝ → ℝ := fun x => min (max x (a - δ)) (b + δ) - (a + b) / 2 with hf
  set i : ℝ → ℝ := fun x => if a ≤ x ∧ x ≤ b then 1 else 0 with hi
  have hfb : ∀ x, |f x| ≤ c := fun x => by
    rw [abs_le]; simp only [hf, hc]
    constructor
    · have : a - δ ≤ min (max x (a - δ)) (b + δ) := le_min (le_max_right _ _) (by linarith)
      linarith
    · have := min_le_right (max x (a - δ)) (b + δ)
      linarith
  have hEW : ∑ ω ∈ s, p ω * |W ω| ≤ 1 := h.cs_one W zero_le_one (by rw [h1]; norm_num)
  have e1 := h.stein_id f
  have e2 := h.quad i
  have l1 : ∑ ω ∈ s, p ω * ((W ω - W' ω) ^ 2 * i (W ω)) ≤
      ∑ ω ∈ s, p ω * ((W ω - W' ω) * (f (W ω) - f (W' ω))) := by
    refine sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (h.nonneg ω hω)
    have hmono : 0 ≤ (W ω - W' ω) * (f (W ω) - f (W' ω)) := by
      have hm : Monotone f := fun x y hxy =>
        sub_le_sub_right (min_le_min_right _ (max_le_max_right _ hxy)) _
      rcases le_total (W ω) (W' ω) with hh | hh
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hm hh])
      · exact mul_nonneg (by linarith) (by linarith [hm hh])
    by_cases hh : a ≤ W ω ∧ W ω ≤ b
    · have hd := abs_le.1 (hδ ω hω)
      have g1 : f (W ω) = W ω - (a + b) / 2 := by
        simp only [hf]; rw [max_eq_left (by linarith [hh.1]), min_eq_left (by linarith [hh.2])]
      have g2 : f (W' ω) = W' ω - (a + b) / 2 := by
        simp only [hf]; rw [max_eq_left (by linarith [hh.1]), min_eq_left (by linarith [hh.2])]
      simp only [hi, hh]
      rw [g1, g2]
      apply le_of_eq
      simp only [and_self, ite_true]
      ring
    · simp only [hi, hh, ite_false, mul_zero]; exact hmono
  have l2 : ∑ ω ∈ s, p ω * (W ω * f (W ω)) ≤ c := by
    calc _ ≤ ∑ ω ∈ s, c * (p ω * |W ω|) := by
          refine sum_le_sum fun ω hω => ?_
          have : W ω * f (W ω) ≤ |W ω| * c := (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfb (W ω)) (abs_nonneg _))
          have := mul_le_mul_of_nonneg_left this (h.nonneg ω hω)
          linarith
      _ ≤ c := by rw [← mul_sum]; nlinarith
  have l3 : ∑ ω ∈ s, p ω * (V ω * i (W ω)) ≤ c := by
    refine le_trans ?_ l2
    rw [e1, e2] at l1
    exact le_of_mul_le_mul_left l1 (by positivity)
  have l4 := h.cs_one (fun ω => V ω - 1) hR0 hR
  have l5 : ∑ ω ∈ s, p ω * i (W ω) ≤ ∑ ω ∈ s, (p ω * (V ω * i (W ω)) + p ω * |V ω - 1|) := by
    refine sum_le_sum fun ω hω => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (h.nonneg ω hω)
    have := neg_abs_le (V ω - 1)
    by_cases hh : a ≤ W ω ∧ W ω ≤ b
    · simp only [hi, hh]; simp; linarith
    · simp only [hi, hh, ite_false, mul_zero, zero_add]; exact abs_nonneg _
  rw [sum_add_distrib] at l5
  linarith

/-- **Lemma K (b).** -/
theorem kolmogorov (h : ExPair s p W W' V lam) (h1 : ∑ ω ∈ s, p ω * W ω ^ 2 = 1) {δ R : ℝ}
    (hδ : ∀ ω ∈ s, |W ω - W' ω| ≤ δ) (hR0 : 0 ≤ R)
    (hR : ∑ ω ∈ s, p ω * (V ω - 1) ^ 2 ≤ R ^ 2) (z : ℝ) :
    |∑ ω ∈ s, p ω * (if W ω ≤ z then 1 else 0) - Phi z| ≤ 3 * R + 3.13 * δ + δ * R / 2 := by
  have hl := h.lam_pos
  have hδ0 : 0 ≤ δ := by
    by_contra hc
    have : s = ∅ := eq_empty_of_forall_notMem fun ω hω => hc ((abs_nonneg _).trans (hδ ω hω))
    have := h.sum_one; simp_all
  set f' : ℝ → ℝ := fun w => w * stein z w + (if w ≤ z then 1 else 0) - Phi z with hf'
  set q : ℝ → ℝ := fun w => δ / 2 * (|w| + 1.26) + if z - δ ≤ w ∧ w ≤ z + δ then 1 else 0 with hq
  have hq0 : ∀ w, 0 ≤ q w := fun w => by simp only [hq]; positivity
  have hEW : ∑ ω ∈ s, p ω * |W ω| ≤ 1 := h.cs_one W zero_le_one (by rw [h1]; norm_num)
  have hEV := h.cs_one (fun ω => V ω - 1) hR0 hR
  have hEVW := h.cs (fun ω => V ω - 1) W hR0 zero_le_one hR (by rw [h1]; norm_num)
  have hV1 : ∑ ω ∈ s, p ω * V ω = 1 := h.mean_V.trans h1
  have hsb := h.small_ball h1 hδ hR0 hR (a := z - δ) (b := z + δ) (by linarith)
  -- the left side is `E[f'(W) - W f(W)]`
  have e0 : ∑ ω ∈ s, p ω * (if W ω ≤ z then 1 else 0) - Phi z =
      ∑ ω ∈ s, p ω * (f' (W ω)) - ∑ ω ∈ s, p ω * (W ω * stein z (W ω)) := by
    have : Phi z = ∑ ω ∈ s, p ω * Phi z := by rw [← sum_mul, h.sum_one, one_mul]
    conv_lhs => rw [this]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by simp only [hf']; ring
  have e1 := h.stein_id (stein z)
  have e2 := h.quad f'
  -- the error of the expansion
  have l1 : |∑ ω ∈ s, p ω * ((W ω - W' ω) * (stein z (W ω) - stein z (W' ω))) -
      ∑ ω ∈ s, p ω * ((W ω - W' ω) ^ 2 * f' (W ω))| ≤
      ∑ ω ∈ s, p ω * ((W ω - W' ω) ^ 2 * q (W ω)) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω hω => ?_)
    have hx := stein_expand z (W ω) (W' ω)
    set D := W ω - W' ω with hD
    have hDδ : |D| ≤ δ := hδ ω hω
    have e : p ω * (D * (stein z (W ω) - stein z (W' ω))) - p ω * (D ^ 2 * f' (W ω)) =
        p ω * (D * (stein z (W ω) - stein z (W' ω) - D * f' (W ω))) := by ring
    rw [e, abs_mul, abs_of_nonneg (h.nonneg ω hω), abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (h.nonneg ω hω)
    refine (mul_le_mul_of_nonneg_left hx (abs_nonneg D)).trans ?_
    have i1 : (if |W ω - z| ≤ |D| then (1 : ℝ) else 0) ≤
        if z - δ ≤ W ω ∧ W ω ≤ z + δ then 1 else 0 := by
      by_cases hh : |W ω - z| ≤ |D|
      · have := abs_le.1 (hh.trans hDδ)
        rw [ite_eq_left hh, ite_eq_left ⟨by linarith, by linarith⟩]
      · rw [ite_eq_right hh]; positivity
    have i2 : 0 ≤ D ^ 2 := sq_nonneg D
    have i3 : |D| * |D| = D ^ 2 := by rw [← sq, sq_abs]
    have i4 : 0 ≤ (|W ω| + 1.26) * D ^ 2 / 2 := by positivity
    calc _ = |D| * ((|W ω| + 1.26) * D ^ 2 / 2) +
          (|D| * |D|) * (if |W ω - z| ≤ |D| then (1 : ℝ) else 0) := by ring
      _ ≤ δ * ((|W ω| + 1.26) * D ^ 2 / 2) +
          D ^ 2 * (if z - δ ≤ W ω ∧ W ω ≤ z + δ then 1 else 0) := by
          rw [i3]
          exact add_le_add (mul_le_mul_of_nonneg_right hDδ i4) (mul_le_mul_of_nonneg_left i1 i2)
      _ = _ := by simp only [hq]; ring
  rw [e1, e2, h.quad q, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)] at l1
  have l2 := le_of_mul_le_mul_left l1 (by positivity)
  -- `E[V q(W)]`
  have l3 : ∑ ω ∈ s, p ω * (V ω * q (W ω)) ≤ 2 * R + 3.13 * δ + δ * R / 2 := by
    have e3 : ∀ ω ∈ s, p ω * (V ω * q (W ω)) ≤
        δ / 2 * (p ω * |W ω|) + δ / 2 * (p ω * (|V ω - 1| * |W ω|)) + δ / 2 * 1.26 * (p ω * V ω) +
        (p ω * (if z - δ ≤ W ω ∧ W ω ≤ z + δ then 1 else 0) + p ω * |V ω - 1|) := by
      intro ω hω
      have hp := h.nonneg ω hω
      have a1 := le_abs_self (V ω - 1)
      have a2 : V ω * |W ω| ≤ |W ω| + |V ω - 1| * |W ω| := by
        nlinarith [mul_le_mul_of_nonneg_right a1 (abs_nonneg (W ω))]
      have a3 : V ω * (if z - δ ≤ W ω ∧ W ω ≤ z + δ then (1 : ℝ) else 0) ≤
          (if z - δ ≤ W ω ∧ W ω ≤ z + δ then 1 else 0) + |V ω - 1| := by
        split_ifs
        · linarith
        · simp
      have a4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a2 hp)
        (by positivity : 0 ≤ δ / 2)
      have a5 := mul_le_mul_of_nonneg_left a3 hp
      simp only [hq]
      nlinarith
    refine (sum_le_sum e3).trans ?_
    simp only [sum_add_distrib, ← mul_sum]
    rw [hV1]
    have b1 := mul_le_mul_of_nonneg_left hEW (by positivity : 0 ≤ δ / 2)
    have b2 := mul_le_mul_of_nonneg_left hEVW (by positivity : 0 ≤ δ / 2)
    have b3 : (z + δ - (z - δ)) / 2 = δ := by ring
    rw [b3] at hsb
    linarith
  -- `E[(V - 1) f'(W)]`
  have l4 : |∑ ω ∈ s, p ω * (V ω * f' (W ω)) - ∑ ω ∈ s, p ω * f' (W ω)| ≤ R := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun ω hω => ?_) hEV)
    have : p ω * (V ω * f' (W ω)) - p ω * f' (W ω) = p ω * ((V ω - 1) * f' (W ω)) := by ring
    rw [this, abs_mul, abs_of_nonneg (h.nonneg ω hω), abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (h.nonneg ω hω)
    have := mul_le_mul_of_nonneg_left (stein_deriv_le z (W ω)) (abs_nonneg (V ω - 1))
    rwa [mul_one] at this
  rw [e0]
  rw [abs_le] at l2 l4 ⊢
  constructor <;> linarith [l2.1, l2.2, l4.1, l4.2]

/-- Smooth version: `f'` Lipschitz with constant `L`, `T` a bound for `E|W - W'|³ / (2 lam)`. -/
theorem smooth (h : ExPair s p W W' V lam) {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) {L T : ℝ}
    (hL : ∀ x y, |f' x - f' y| ≤ L * |x - y|) (hL0 : 0 ≤ L)
    (hT : ∑ ω ∈ s, p ω * |W ω - W' ω| ^ 3 ≤ 2 * lam * T) :
    |∑ ω ∈ s, p ω * (W ω * f (W ω)) - ∑ ω ∈ s, p ω * (V ω * f' (W ω))| ≤ L / 2 * T := by
  have hl := h.lam_pos
  have l1 : |∑ ω ∈ s, p ω * ((W ω - W' ω) * (f (W ω) - f (W' ω))) -
      ∑ ω ∈ s, p ω * ((W ω - W' ω) ^ 2 * f' (W ω))| ≤ L / 2 * (2 * lam * T) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left hT (by positivity)))
    rw [mul_sum]
    refine sum_le_sum fun ω hω => ?_
    have hx := taylor_lip hf (w := W ω) (c := L) (fun u => hL u (W ω)) (W' ω)
    set D := W ω - W' ω with hD
    have e : p ω * (D * (f (W ω) - f (W' ω))) - p ω * (D ^ 2 * f' (W ω)) =
        p ω * (D * -(f (W' ω) - f (W ω) - (W' ω - W ω) * f' (W ω))) := by rw [hD]; ring
    rw [e, abs_mul, abs_of_nonneg (h.nonneg ω hω), abs_mul, abs_neg]
    have e2 : (W' ω - W ω) ^ 2 = |D| ^ 2 := by rw [sq_abs, hD]; ring
    rw [e2] at hx
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (abs_nonneg D)) (h.nonneg ω hω)
    linarith [this, (by ring : p ω * (|D| * (L * |D| ^ 2 / 2)) = L / 2 * (p ω * |D| ^ 3))]
  rw [h.stein_id f, h.quad f', ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)] at l1
  refine le_of_mul_le_mul_left (l1.trans_eq ?_) (by positivity : 0 < 2 * lam)
  ring

end ExPair

end LastTools
