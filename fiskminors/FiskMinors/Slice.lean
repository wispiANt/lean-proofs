module
public import FiskMinors.Fractions
public import PaperLib.Analysis.Interlacing.Wagner
import Mathlib.Order.Interval.Set.Infinite

@[expose] public noncomputable section
open Polynomial Filter Topology
namespace Fisk

/-- Moving vertically up in the upper half-plane increases the distance to
each root of a stable polynomial. -/
private theorem vertical_norm {p : ℂ[X]} (h : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0)
    {x z : ℂ} (hr : x.re = z.re) (hx : 0 ≤ x.im) (hz : x.im ≤ z.im) :
    ‖p.eval x‖ ≤ ‖p.eval z‖ := by
  have hp : ∀ a ∈ p.roots, a.im ≤ 0 := fun a ha =>
    le_of_not_gt fun hpos => h a hpos (isRoot_of_mem_roots ha)
  have hprod (s : Multiset ℂ) (hs : ∀ a ∈ s, a.im ≤ 0) :
      ‖(s.map fun a => x - a).prod‖ ≤ ‖(s.map fun a => z - a).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      refine mul_le_mul ?_ (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
        (norm_nonneg _) (norm_nonneg _)
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, hr]
      exact add_le_add le_rfl (mul_self_le_mul_self
        (sub_nonneg.mpr ((hs a (Multiset.mem_cons_self _ _)).trans hx))
        (sub_le_sub hz le_rfl))
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots x, (IsAlgClosed.splits p).eval_eq_prod_roots z,
    norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hprod _ hp) (norm_nonneg _)

private def evalY (F : B) (x : ℂ) := F.map (eval₂RingHom Complex.ofRealHom x)

private theorem evalY_zero (F : B) (x : ℂ) :
    (evalY F x).eval 0 = val (F.coeff 0) x := by
  rw [← coeff_zero_eq_eval_zero, evalY, coeff_map]
  rfl

private theorem evalY_poly (F : B) (y : ℂ) :
    ∃ p : ℂ[X], ∀ x : ℂ, (evalY F x).eval y = p.eval x := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG =>
    obtain ⟨p, hp⟩ := hF
    obtain ⟨q, hq⟩ := hG
    refine ⟨p + q, fun x => ?_⟩
    rw [eval_add, ← hp, ← hq]
    simp [evalY]
  | monomial n a =>
    refine ⟨a.map Complex.ofRealHom * C (y ^ n), fun x => ?_⟩
    rw [evalY, map_monomial, eval_monomial, eval_mul, eval_C, eval_map]
    rfl

private theorem Stable.vertical {F : B} (hs : Stable F) {x z : ℂ} (hr : x.re = z.re)
    (hx : 0 ≤ x.im) (hz : x.im ≤ z.im) :
    ‖val (F.coeff 0) x‖ ≤ ‖val (F.coeff 0) z‖ := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).continuousWithinAt
      (s := Set.Ioi 0) |>.tendsto.mul_const Complex.I
  rw [← evalY_zero, ← evalY_zero]
  apply le_of_tendsto_of_tendsto
    (((evalY F x).continuous.continuousAt.tendsto.comp ht).norm)
    (((evalY F z).continuous.continuousAt.tendsto.comp ht).norm)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hy : 0 < ((t : ℂ) * Complex.I).im := by simpa using (show 0 < t from ht)
  obtain ⟨p, hp⟩ := evalY_poly F ((t : ℂ) * Complex.I)
  simp only [Function.comp_apply, hp]
  exact vertical_norm (p := p) (fun w hw => by rw [← hp]; exact hs w _ hw hy) hr hx hz

/-- A zero at positive height forces an infinite vertical segment of zeros
in the specialization, so this can only happen for the zero polynomial. -/
theorem Stable.specialize_zero {F : B} (hs : Stable F) (hf : F.coeff 0 ≠ 0)
    (z : ℂ) (hz : 0 < z.im) : val (F.coeff 0) z ≠ 0 := by
  intro he
  let line := fun t : ℝ => (⟨z.re, t⟩ : ℂ)
  have hi : Function.Injective line := fun _ _ h => congrArg Complex.im h
  refine (show {x | ((F.coeff 0).map Complex.ofRealHom).IsRoot x}.Infinite from ?_)
    (finite_setOfPred_isRoot (Polynomial.map_ne_zero hf))
  apply (Set.Infinite.image (hi.injOn) (Set.Ioo_infinite hz)).mono
  rintro _ ⟨t, ht, rfl⟩
  have h := hs.vertical (x := line t) (z := z) rfl ht.1.le ht.2.le
  rw [he, norm_zero, norm_le_zero_iff] at h
  change ((F.coeff 0).map Complex.ofRealHom).eval (line t) = 0
  rwa [eval_map]

private theorem log_derivative_im {p : ℂ[X]} (h : ∀ y : ℂ, 0 < y.im → p.eval y ≠ 0)
    (h0 : p.eval 0 ≠ 0) : (p.derivative.eval 0 / p.eval 0).im ≤ 0 := by
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero h0]
  have hs (s : Multiset ℂ) (hs : ∀ a ∈ s, a.im ≤ 0) :
      (s.map fun a => 1 / (0 - a)).sum.im ≤ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
      refine add_nonpos ?_ (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      rw [one_div, Complex.inv_im, Complex.sub_im, Complex.zero_im, zero_sub, neg_neg]
      exact div_nonpos_of_nonpos_of_nonneg (hs a (Multiset.mem_cons_self _ _))
        (Complex.normSq_nonneg _)
  exact hs _ fun a ha => le_of_not_gt fun hpos => h a hpos (isRoot_of_mem_roots ha)

/-- The first two slices give the logarithmic derivative at zero. -/
theorem Stable.slice_ratio {F : B} (hs : Stable F) (hf : F.coeff 0 ≠ 0)
    (x : ℂ) (hx : 0 < x.im) :
    (val (F.coeff 1) x / val (F.coeff 0) x).im ≤ 0 := by
  have h0 : (evalY F x).eval 0 ≠ 0 := by
    rw [evalY_zero]
    exact hs.specialize_zero hf x hx
  have h := log_derivative_im (p := evalY F x) (fun y hy => hs x y hx hy) h0
  rw [evalY_zero, ← coeff_zero_eq_eval_zero, coeff_derivative, Nat.zero_add, Nat.cast_zero,
    zero_add, mul_one, evalY, coeff_map] at h
  exact h

private theorem pos_leading_slice {f : P} (hf : f ≠ 0) (hc : ∀ i, 0 ≤ f.coeff i) :
    0 < f.leadingCoeff :=
  (hc f.natDegree).lt_of_ne (leadingCoeff_ne_zero.mpr hf).symm

theorem Stable.slice_nonpos {F : B} (hs : Stable F) (hc : ∀ i j, 0 ≤ (F.coeff j).coeff i)
    (hf : F.coeff 0 ≠ 0) : (F.coeff 0).IsNonposRealRooted := by
  have hl := pos_leading_slice hf (fun i => hc i 0)
  refine ⟨⟨splits_of_aeval_complex_ne_zero hf (hs.specialize_zero hf), hl⟩, ?_⟩
  intro r hr
  by_contra! hpos
  have he : (F.coeff 0).eval r = 0 := isRoot_of_mem_roots hr
  apply he.not_gt
  rw [eval_eq_sum_range]
  apply Finset.sum_pos' (fun i _ => mul_nonneg (hc i 0) (pow_nonneg hpos.le _))
  exact ⟨(F.coeff 0).natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _),
    mul_pos hl (pow_pos hpos _)⟩

theorem Stable.slice_deletions {F : B} (hs : Stable F) (hc : ∀ i j, 0 ≤ (F.coeff j).coeff i)
    (hf : F.coeff 0 ≠ 0) (hg : F.coeff 1 ≠ 0) :
    Deletions (F.coeff 0) (F.coeff 1) := by
  have h := hs.slice_nonpos hc hf
  exact deletions_of_ratio h.leadingCoeff_pos (pos_leading_slice hg (fun i => hc i 1))
    h.splits (hs.slice_ratio hf)

end Fisk
