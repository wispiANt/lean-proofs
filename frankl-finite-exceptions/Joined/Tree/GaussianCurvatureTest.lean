module

public import Joined.Tree.CurvatureKernelInverse

@[expose] public section

open MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped NNReal BoundedContinuousFunction

namespace WindowTree

/-- The even curvature test in §24.6. -/
noncomputable def curvaturePhi (c x : ℝ) : ℝ := Real.exp (-c*x^2/2)

private noncomputable def phi₁ (c x : ℝ) : ℝ := (-c*x)*curvaturePhi c x

private noncomputable def phi₂ (c x : ℝ) : ℝ := (c^2*x^2-c)*curvaturePhi c x

private theorem phi_deriv (c x : ℝ) :
    HasDerivAt (curvaturePhi c) (phi₁ c x) x := by
  have h := (((hasDerivAt_pow 2 x).const_mul (-c)).div_const 2).exp
  change HasDerivAt (curvaturePhi c)
    (Real.exp (-c*x^2/2) * (-c * ((2 : ℝ)*x^(2-1)) / 2)) x at h
  rw [show Real.exp (-c*x^2/2) * (-c*((2 : ℝ)*x^(2-1))/2) = phi₁ c x by
    norm_num [phi₁,curvaturePhi]; ring] at h
  exact h

private theorem phi₁_deriv (c x : ℝ) :
    HasDerivAt (phi₁ c) (phi₂ c x) x := by
  have h := ((hasDerivAt_id x).const_mul (-c)).mul (phi_deriv c x)
  change HasDerivAt (phi₁ c) (-c*1*curvaturePhi c x + -c*x*phi₁ c x) x at h
  rw [show -c*1*curvaturePhi c x + -c*x*phi₁ c x = phi₂ c x by
    dsimp [phi₁,phi₂]; ring] at h
  exact h

private theorem curvature_test_bounds (c : ℝ) (hc : 0 ≤ c) :
    (∀ x, ‖curvaturePhi c x‖ ≤ 1) ∧ (∀ x, ‖phi₁ c x‖ ≤ c+2) ∧
      ∀ x, ‖phi₂ c x‖ ≤ 3*c := by
  have hphi (x : ℝ) : ‖curvaturePhi c x‖ ≤ 1 := by
    rw [curvaturePhi, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc (sq_nonneg x)])
  have hphiNonneg (x : ℝ) : 0 ≤ curvaturePhi c x := (Real.exp_pos _).le
  have hscale (x : ℝ) : c*x^2*curvaturePhi c x ≤ 2 := by
    let u := c*x^2/2
    have h : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
    have he : c*x^2*curvaturePhi c x = 2*(u*Real.exp (-u)) := by
      dsimp [curvaturePhi,u]
      ring_nf
    rw [he]
    linarith
  have h1 (x : ℝ) : ‖phi₁ c x‖ ≤ c+2 := by
    have hu : |x| ≤ 1+x^2 := by nlinarith [sq_abs x, sq_nonneg (|x|-1)]
    have hp := hphi x
    rw [Real.norm_of_nonneg (hphiNonneg x)] at hp
    rw [phi₁, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hc,
      Real.norm_eq_abs x, Real.norm_of_nonneg (hphiNonneg x)]
    have hu' := mul_le_mul_of_nonneg_right hu (show 0 ≤ c*curvaturePhi c x by positivity [hphiNonneg x])
    nlinarith only [hu', mul_le_mul_of_nonneg_left hp hc, hscale x]
  have h2 (x : ℝ) : ‖phi₂ c x‖ ≤ 3*c := by
    rw [phi₂, norm_mul, Real.norm_of_nonneg (hphiNonneg x), Real.norm_eq_abs]
    have hp := hphi x
    rw [Real.norm_of_nonneg (hphiNonneg x)] at hp
    have ht : |c^2*x^2-c| ≤ c^2*x^2+c := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), abs_of_nonneg hc]
    nlinarith only [mul_le_mul_of_nonneg_right ht (hphiNonneg x),
      mul_le_mul_of_nonneg_left (hscale x) hc, mul_le_mul_of_nonneg_left hp hc]
  exact ⟨hphi,h1,h2⟩

/-- The centred curvature test admits an even inverse with quadratic
growth and the linear first-derivative bound. In particular, the
solution at the origin is of order v = σ². -/
theorem gaussian_curvature_test_inverse (v : ℝ≥0) (a c : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hc : 0 ≤ c) :
    ∃ (g g₁ : ℝ → ℝ) (g₂ : ℝ →ᵇ ℝ),
      (∀ x, HasDerivAt g (g₁ x) x) ∧ (∀ x, HasDerivAt g₁ (g₂ x) x) ∧
      (∀ x, g (-x) = g x) ∧ (∫ y, g y ∂gaussianReal 0 v) = 0 ∧
      (∀ x, ‖g x‖ ≤ 6*c*(x^2+v)) ∧ (∀ x, ‖g₁ x‖ ≤ 6*c*‖x‖) ∧ ‖g₂‖ ≤ 6*c ∧
      ∀ x, g x + gaussianCurvatureAverage v (-a) g x -
        2*gaussianCurvatureAverage v ((1-a)/2) g x =
        curvaturePhi c x - ∫ y, curvaturePhi c y ∂gaussianReal 0 v := by
  obtain ⟨hphi,h1,h2⟩ := curvature_test_bounds c hc
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨curvaturePhi c, continuous_iff_continuousAt.mpr (fun x => (phi_deriv c x).continuousAt)⟩
    2 (fun x y => by simpa using dist_le_two_norm' hphi x y)
  let f₁ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨phi₁ c, continuous_iff_continuousAt.mpr (fun x => (phi₁_deriv c x).continuousAt)⟩
    (2*(c+2)) (dist_le_two_norm' h1)
  let f₂ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨phi₂ c, by unfold phi₂ curvaturePhi; fun_prop⟩ (6*c)
    (fun x y => by
      change dist (phi₂ c x) (phi₂ c y) ≤ 6*c
      simpa only [show (2 : ℝ)*(3*c)=6*c by ring] using dist_le_two_norm' h2 x y)
  have he (x : ℝ) : f (-x) = f x := by change curvaturePhi c (-x) = curvaturePhi c x; simp [curvaturePhi]
  have he₂ (x : ℝ) : f₂ (-x) = f₂ x := by change phi₂ c (-x) = phi₂ c x; simp [phi₂, curvaturePhi]
  have hn : ‖f₂‖ ≤ 3*c :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr h2
  obtain ⟨g,g₁,g₂,hD,hD₁,hEven,hMean,hGrow,hGrow₁,hSecond,_,hInv⟩ :=
    gaussianCurvatureKernelInverse v a ha ha' f f₁ f₂ he he₂ (phi_deriv c) (phi₁_deriv c)
  have hh : 2*‖f₂‖ ≤ 6*c := by linarith
  exact ⟨g,g₁,g₂,hD,hD₁,hEven,hMean,
    fun x => (hGrow x).trans (mul_le_mul_of_nonneg_right hh (by positivity)),
    fun x => (hGrow₁ x).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)),
    hSecond.trans hh,hInv⟩


/-- The primitive in §24.6(d) has a quadratic Taylor remainder.
The bound is uniform in both ranks. -/
theorem gaussian_curvature_taylor (c : ℝ) (hc : 0 ≤ c) (x y : ℝ) :
    |originPrimitive (curvaturePhi c) y - originPrimitive (curvaturePhi c) x -
      (y-x)*curvaturePhi c x| ≤ (c+2)*(y-x)^2 := by
  have hφ := (curvature_test_bounds c hc).2.1
  have hφlip (z : ℝ) : ‖curvaturePhi c z - curvaturePhi c x‖ ≤ (c+2)*‖z-x‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (phi_deriv c t).differentiableAt)
      (fun t _ => (phi_deriv c t).deriv.symm ▸ hφ t)
      (Set.mem_univ x) (Set.mem_univ z)
  let F := fun z => originPrimitive (curvaturePhi c) z - z*curvaturePhi c x
  have hd (z : ℝ) : HasDerivAt F (curvaturePhi c z - curvaturePhi c x) z := by
    have hcont : Continuous (curvaturePhi c) := by unfold curvaturePhi; fun_prop
    have hp := originPrimitive_hasDerivAt _ hcont z
    have hsub := hp.sub ((hasDerivAt_id z).mul_const (curvaturePhi c x))
    change HasDerivAt F (curvaturePhi c z - 1*curvaturePhi c x) z at hsub
    simpa only [one_mul] using hsub
  have he := (convex_Icc (min x y) (max x y)).norm_image_sub_le_of_norm_deriv_le
    (f := F) (C := (c+2)*‖y-x‖) (fun z _ => (hd z).differentiableAt)
    (fun z hz => by
      rw [(hd z).deriv]
      exact (hφlip z).trans (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hz) (by linarith)))
    (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  simp only [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at he
  have hdiff : F y - F x = originPrimitive (curvaturePhi c) y -
      originPrimitive (curvaturePhi c) x - (y-x)*curvaturePhi c x := by dsimp [F]; ring
  rwa [hdiff] at he


/-- The primitive has zero mean under every centered Gaussian,
including the variance-zero limit. -/
theorem gaussian_curvature_primitive_mean (c : ℝ) (v : ℝ≥0) :
    (∫ x, originPrimitive (curvaturePhi c) x ∂gaussianReal 0 v) = 0 := by
  let ψ := originPrimitive (curvaturePhi c)
  have hmeas : Measurable ψ := by
    apply Continuous.measurable
    exact continuous_iff_continuousAt.mpr fun x =>
      (originPrimitive_hasDerivAt _ (by unfold curvaturePhi; fun_prop) x).continuousAt
  have h := integral_map (μ := gaussianReal 0 v) (f := ψ)
    (show AEMeasurable (fun y : ℝ => -y) (gaussianReal 0 v) by fun_prop)
    hmeas.aestronglyMeasurable
  rw [gaussianReal_map_neg, neg_zero] at h
  have hodd (x : ℝ) : ψ (-x) = -ψ x :=
    originPrimitive_even_to_odd _ (by simp [curvaturePhi]) x
  simp only [hodd, integral_neg] at h
  change (∫ x, ψ x ∂gaussianReal 0 v) = 0
  linarith only [h]

/-- Pointwise control of the linear mean correction in §24.6(d). -/
theorem gaussian_curvature_one_sub (c : ℝ) (hc : 0 ≤ c) (x : ℝ) :
    0 ≤ 1-curvaturePhi c x ∧ 1-curvaturePhi c x ≤ c*x^2/2 := by
  unfold curvaturePhi
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc (sq_nonneg x)]))
  · linarith [Real.add_one_le_exp (-c*x^2/2)]


/-- Explicit derivatives of the exact primitive, with the bounds needed
for the smooth normal comparison in §24.6(d). -/
theorem gaussian_curvature_primitive_derivatives (c : ℝ) (hc : 0 ≤ c) :
    ∃ f₂ f₃ : ℝ → ℝ, ∀ x,
      HasDerivAt (originPrimitive (curvaturePhi c)) (curvaturePhi c x) x ∧
      HasDerivAt (curvaturePhi c) (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x ∧
      |f₂ x| ≤ c+2 ∧ |f₃ x| ≤ 3*c := by
  obtain ⟨_,h₂,h₃⟩ := curvature_test_bounds c hc
  exact ⟨phi₁ c, phi₂ c, fun x => ⟨originPrimitive_hasDerivAt _ (by unfold curvaturePhi; fun_prop) x,
    phi_deriv c x, phi₁_deriv c x, by simpa only [Real.norm_eq_abs] using h₂ x,
    by simpa only [Real.norm_eq_abs] using h₃ x⟩⟩

end WindowTree
