module

public import Joined.WindowMerge.SplitQuadrantSums

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

private theorem ray_mem (a R x : ℝ) (hx : x ∈ Ioc (0:ℝ) R) (i : Fin 2) :
    (if i = 0 then a+x else a-x) ∈ Icc (a-R) (a+R) := by
  split_ifs <;> constructor <;> linarith [hx.1,hx.2]

private theorem reflect_interval (f : ℝ → ℝ) (a R M : ℝ) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x ∈ Icc (a-R) (a+R), |f x| ≤ M) :
    (∫ x in (a-R)..(a+R), f x) =
      ∑ i : Fin 2, ∫ x in Ioc (0:ℝ) R, f (if i = 0 then a+x else a-x) := by
  have hi (u v : ℝ) (hu : a-R ≤ u) (hv : v ≤ a+R) (huv : u ≤ v) :
      IntervalIntegrable f volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    refine (integrable_const M).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa only [Real.norm_eq_abs] using hb x ⟨hu.trans hx.1.le,hx.2.trans hv⟩
  have h₁ := hi (a-R) a le_rfl (by linarith) (by linarith)
  have h₂ := hi a (a+R) (by linarith) le_rfl (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  simp only [Fin.sum_univ_two, ↓reduceIte, one_ne_zero, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left,
    add_zero, sub_zero]
  exact add_comm _ _

/-- A bounded measurable kernel on the centered square can be
integrated on the four positive quadrants with the same product
measure. Reflections exchange the open and closed endpoints. -/
theorem split_rectangle_rays (f : ℝ × ℝ → ℝ) (a b R M : ℝ) (hR : 0 < R)
    (hf : Measurable f)
    (hb : ∀ x ∈ Icc (a-R) (a+R), ∀ y ∈ Icc (b-R) (b+R), |f (x,y)| ≤ M) :
    let r (c : ℝ) (i : Fin 2) (x : ℝ) := if i = 0 then c+x else c-x
    let m := volume.restrict (Ioc (0:ℝ) R)
    (∫ x in (a-R)..(a+R), ∫ y in (b-R)..(b+R), f (x,y)) =
      ∑ i, ∑ j, ∫ z, f (r a i z.1, r b j z.2) ∂m.prod m := by
  intro r m
  let g (x : ℝ) := ∫ y in (b-R)..(b+R), f (x,y)
  let n := volume.restrict (Ioc (b-R) (b+R))
  have hbb : b-R ≤ b+R := by linarith
  have hg : g = fun x => ∫ y, f (x,y) ∂n := by
    funext x
    exact intervalIntegral.integral_of_le hbb
  have hgm : Measurable g := by
    rw [hg]
    exact (hf.stronglyMeasurable.integral_prod_right').measurable
  have hgb : ∀ x ∈ Icc (a-R) (a+R), |g x| ≤ ∫ _ : ℝ, M ∂n := by
    intro x hx
    rw [hg, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (integrable_const M)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    simpa only [Real.norm_eq_abs] using hb x hx y ⟨hy.1.le,hy.2⟩
  refine (reflect_interval g a R _ hR hgm hgb).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  let F (j : Fin 2) (z : ℝ × ℝ) := f (r a i z.1, r b j z.2)
  have hr (c : ℝ) (j : Fin 2) : Measurable (r c j) := by
    unfold r
    split_ifs <;> fun_prop
  have hi (j : Fin 2) : Integrable (F j) (m.prod m) := by
    have hm : Measurable (F j) := hf.comp
      (((hr a i).comp measurable_fst).prodMk ((hr b j).comp measurable_snd))
    refine (integrable_const M).mono' hm.aestronglyMeasurable ?_
    have hmem : ∀ᵐ z ∂m.prod m, z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R := by
      unfold m
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with z hz
    simpa only [Real.norm_eq_abs, F, r] using hb _ (ray_mem a R _ hz.1 i) _ (ray_mem b R _ hz.2 j)
  calc
    _ = ∫ x, ∑ j, ∫ y, F j (x,y) ∂m ∂m := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact reflect_interval (fun y => f (r a i x,y)) b R M hR
        (hf.comp (measurable_const.prodMk measurable_id)) (hb _ (ray_mem a R _ hx i))
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => (hi j).integral_prod_left)]
      exact Finset.sum_congr rfl fun j _ => (integral_prod _ (hi j)).symm


/-- Dominate the absolute displacement from the sum of the centers by
the sum of the two radii, also for exponent zero in the variance test. -/
theorem split_weighted_rectangle_le (f : ℝ × ℝ → ℝ) (a b R M u : ℝ)
    (hR : 0 < R) (hu : 0 ≤ u) (hf : Measurable f)
    (hb : ∀ x ∈ Icc (a-R) (a+R), ∀ y ∈ Icc (b-R) (b+R), |f (x,y)| ≤ M) :
    let r (c : ℝ) (i : Fin 2) (x : ℝ) := if i = 0 then c+x else c-x
    let m := volume.restrict (Ioc (0:ℝ) R)
    (∫ x in (a-R)..(a+R), ∫ y in (b-R)..(b+R), |x+y-(a+b)|^u*|f (x,y)|) ≤
      ∑ i, ∑ j, ∫ z, (z.1+z.2)^u*|f (r a i z.1, r b j z.2)| ∂m.prod m := by
  intro r m
  let F (z : ℝ × ℝ) := |z.1+z.2-(a+b)|^u*|f z|
  have hF : Measurable F := by unfold F; fun_prop
  have hbound x (hx : x ∈ Icc (a-R) (a+R)) y (hy : y ∈ Icc (b-R) (b+R)) :
      |F (x,y)| ≤ (2*R)^u*M := by
    have hxy : |x+y-(a+b)| ≤ 2*R := abs_le.mpr (by
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
    unfold F
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))]
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hxy hu) (hb x hx y hy)
      (abs_nonneg _) (by positivity)
  refine (split_rectangle_rays F a b R _ hR hF hbound).le.trans ?_
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  let D (z : ℝ × ℝ) := f (r a i z.1, r b j z.2)
  have hr (c : ℝ) (j : Fin 2) : Measurable (r c j) := by
    unfold r
    split_ifs <;> fun_prop
  have hd : Measurable D := hf.comp
    (((hr a i).comp measurable_fst).prodMk ((hr b j).comp measurable_snd))
  have hmem : ∀ᵐ z ∂m.prod m, z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R := by
    unfold m
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hi : Integrable (fun z => (z.1+z.2)^u*|D z|) (m.prod m) := by
    refine (integrable_const ((2*R)^u*M)).mono' (by fun_prop) ?_
    filter_upwards [hmem] with z hz
    have hn := add_nonneg hz.1.1.le hz.2.1.le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn _) (abs_nonneg _))]
    exact mul_le_mul (Real.rpow_le_rpow hn (by linarith [hz.1.2,hz.2.2] : z.1+z.2 ≤ 2*R) hu)
      (hb _ (ray_mem a R _ hz.1 i) _ (ray_mem b R _ hz.2 j)) (abs_nonneg _) (by positivity)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) hi ?_
  filter_upwards [hmem] with z hz
  have hxy : |r a i z.1+r b j z.2-(a+b)| ≤ z.1+z.2 := by
    unfold r
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hz.1.1,hz.2.1]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hxy hu) (abs_nonneg _)


private theorem tail_spread_unit {W : Type*} [MeasurableSpace W] (mu0 : Measure W) [IsProbabilityMeasure mu0]
      (Z : W → ℝ) (x : ℝ) :
      measuredCutoffTail mu0 Z x*(1-measuredCutoffTail mu0 Z x) ∈ Icc (0:ℝ) 1 := by
    have hx' : measuredCutoffTail mu0 Z x ∈ Icc (0:ℝ) 1 := by
      refine ⟨measureReal_nonneg, ?_⟩
      exact (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
    exact ⟨mul_nonneg hx'.1 (sub_nonneg.mpr hx'.2),
      (mul_le_of_le_one_right hx'.1 (sub_le_self _ hx'.1)).trans hx'.2⟩

/-- The covariance Q and mixed jump kernel D on the original displacement
square. No assumptions about the transformed quadrant kernels are needed. -/
theorem measured_split_kernel_bounds {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (Q D : ℝ × ℝ → ℝ) (a b R h p ρ e k : ℝ)
    (hR : 0 < R) (hh : 2 ≤ h) (hh₃ : h ≤ 3) (hp : h < p)
    (hρ : 0 ≤ ρ) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hx : ∀ᵐ x ∂μ, X x ∈ Icc (a-R) (a+R))
    (hy : ∀ᵐ y ∂ν, Y y ∈ Icc (b-R) (b+R))
    (hQ : Measurable Q) (hD : Measurable D) :
    let U := measuredCutoffTail μ X
    let V := measuredCutoffTail ν Y
    let A x := U x*(1-U x)
    let B y := V y*(1-V y)
    let C := R/(h^(1/p)*(1-(h-1)/(p-1))^(1-1/p))
    let M := (∫ x, |X x-a|^h ∂μ)/h+(∫ y, |Y y-b|^h ∂ν)/h
    (∀ x ∈ Icc (a-R) (a+R), ∀ y ∈ Icc (b-R) (b+R),
      |Q (x,y)| ≤ ρ*Real.sqrt (A x)*Real.sqrt (B y)+e ∧
      |Q (x,y)| ≤ 2*A x ∧ |Q (x,y)| ≤ 2*B y ∧
      |D (x,y)| ≤ k*(A x)^(1-1/p)*(B y)^(1/p) ∧
      |D (x,y)| ≤ k*(A x)^(1/p)*(B y)^(1-1/p)) →
    (∫ x in (a-R)..(a+R), ∫ y in (b-R)..(b+R), |x+y-(a+b)|^(h-2)*|Q (x,y)|) ≤
        16*Real.sqrt (2*ρ)*M+4*(2*R)^(h-2)*e*R^2 ∧
    (∫ x in (a-R)..(a+R), ∫ y in (b-R)..(b+R), |x+y-(a+b)|^(h-1)*|D (x,y)|) ≤
        8*k*C*M := by
  intro U V A B C M hpoint
  let r (c : ℝ) (i : Fin 2) (x : ℝ) := if i = 0 then c+x else c-x
  let T (i j : Fin 2) (z : ℝ × ℝ) := (r a i z.1, r b j z.2)
  have hr (c : ℝ) (i : Fin 2) : Measurable (r c i) := by
    unfold r
    split_ifs <;> fun_prop
  have ht (i j : Fin 2) : Measurable (T i j) :=
    ((hr a i).comp measurable_fst).prodMk ((hr b j).comp measurable_snd)
  have hb (i j : Fin 2) (z : ℝ × ℝ) (hz : z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R) :=
    hpoint _ (ray_mem a R _ hz.1 i) _ (ray_mem b R _ hz.2 j)
  constructor
  · have hq' := measured_covariance_quadrants μ ν X Y hX hY (fun i j => Q ∘ T i j)
      a b R h ρ e hR hh hh₃ hρ he hx hy (fun i j => hQ.comp (ht i j))
      (fun i j z hz => (hb i j z hz).1)
      (fun i j z hz => ⟨(hb i j z hz).2.1,(hb i j z hz).2.2.1⟩)
    refine (split_weighted_rectangle_le Q a b R 2 (h-2) hR (by linarith) hQ ?_).trans ?_
    · intro x hx' y hy'
      exact (hpoint x hx' y hy').2.1.trans (mul_le_of_le_one_right (by norm_num) (tail_spread_unit μ X x).2)
    · refine le_trans (le_of_eq ?_) hq'
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      apply integral_congr_ae
      let m := volume.restrict (Ioc (0:ℝ) R)
      have hmem : ∀ᵐ z ∂m.prod m, z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R := by
        unfold m
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hmem] with z hz
      rw [abs_of_pos (add_pos hz.1.1 hz.2.1)]
      rfl
  · have hd := measured_jump_quadrants μ ν X Y hX hY (fun i j => D ∘ T i j)
      a b R h p k hR hh hh₃ hp hk hx hy (fun i j => hD.comp (ht i j))
      (fun i j z hz => (hb i j z hz).2.2.2.1) (fun i j z hz => (hb i j z hz).2.2.2.2)
    refine (split_weighted_rectangle_le D a b R k (h-1) hR (by linarith) hD ?_).trans hd
    intro x hx' y hy'
    have hp' : 0 < p := by linarith
    have hx₀ : 0 ≤ A x := (tail_spread_unit μ X x).1
    have hy₀ : 0 ≤ B y := (tail_spread_unit ν Y y).1
    have ha : (A x)^(1-1/p) ≤ 1 := Real.rpow_le_one hx₀ (tail_spread_unit μ X x).2
      (sub_nonneg.mpr ((div_le_one hp').2 (by linarith)))
    have hb' : (B y)^(1/p) ≤ 1 := Real.rpow_le_one hy₀ (tail_spread_unit ν Y y).2 (by positivity)
    exact (hpoint x hx' y hy').2.2.2.1.trans
      ((mul_le_of_le_one_right (by positivity) hb').trans (mul_le_of_le_one_right hk ha))


private theorem abs_rectangle_le (f : ℝ × ℝ → ℝ) (a b R M : ℝ) (hR : 0 < R)
    (hf : Measurable f)
    (hb : ∀ x ∈ Icc (a-R) (a+R), ∀ y ∈ Icc (b-R) (b+R), |f (x,y)| ≤ M) :
    |∫ x in (a-R)..(a+R), ∫ y in (b-R)..(b+R), f (x,y)| ≤
      ∫ x in (a-R)..(a+R), ∫ y in (b-R)..(b+R), |f (x,y)| := by
  let m := volume.restrict (Ioc (a-R) (a+R))
  let n := volume.restrict (Ioc (b-R) (b+R))
  have hi : Integrable f (m.prod n) := by
    refine (integrable_const M).mono' hf.aestronglyMeasurable ?_
    unfold m n
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    rw [Real.norm_eq_abs]
    exact hb _ ⟨hz.1.1.le,hz.1.2⟩ _ ⟨hz.2.1.le,hz.2.2⟩
  simp only [intervalIntegral.integral_of_le (by linarith : a-R ≤ a+R),
    intervalIntegral.integral_of_le (by linarith : b-R ≤ b+R)]
  have hn := norm_integral_le_integral_norm (μ := m.prod n) f
  rw [integral_prod _ hi, integral_prod _ hi.norm] at hn
  simpa only [Real.norm_eq_abs, m, n] using hn

/-- Signed derivative terms of the split identity, with a single
multiplicative moment coefficient and the finite covariance loss. -/
theorem measured_raw_split_error {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (Q D : ℝ × ℝ → ℝ) (a b R h p ρ e k : ℝ)
    (hR : 0 < R) (hh : 2 ≤ h) (hh₃ : h ≤ 3) (hp : h < p)
    (hρ : 0 ≤ ρ) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hx : ∀ᵐ x ∂μ, X x ∈ Icc (a-R) (a+R))
    (hy : ∀ᵐ y ∂ν, Y y ∈ Icc (b-R) (b+R))
    (hQ : Measurable Q) (hD : Measurable D) :
    let U := measuredCutoffTail μ X
    let V := measuredCutoffTail ν Y
    let A x := U x*(1-U x)
    let B y := V y*(1-V y)
    let C := R/(h^(1/p)*(1-(h-1)/(p-1))^(1-1/p))
    (∀ x ∈ Icc (a-R) (a+R), ∀ y ∈ Icc (b-R) (b+R),
      |Q (x,y)| ≤ ρ*Real.sqrt (A x)*Real.sqrt (B y)+e ∧
      |Q (x,y)| ≤ 2*A x ∧ |Q (x,y)| ≤ 2*B y ∧
      |D (x,y)| ≤ k*(A x)^(1-1/p)*(B y)^(1/p) ∧
      |D (x,y)| ≤ k*(A x)^(1/p)*(B y)^(1-1/p)) →
    |(∫ x in (a-R)..(a+R), ∫ y in (b-R)..(b+R),
        h*(h-1)*|x+y-(a+b)|^(h-2)*Q (x,y))+
      (∫ x in (a-R)..(a+R), ∫ y in (b-R)..(b+R),
        h*(x+y-(a+b))*|x+y-(a+b)|^(h-2)*D (x,y))| ≤
      (16*(h-1)*Real.sqrt (2*ρ)+8*k*C)*
        ((∫ x, |X x-a|^h ∂μ)+(∫ y, |Y y-b|^h ∂ν))+
        4*h*(h-1)*(2*R)^(h-2)*e*R^2 := by
  intro U V A B C hpoint
  obtain ⟨hq,hd⟩ := measured_split_kernel_bounds μ ν X Y hX hY Q D a b R h p ρ e k
    hR hh hh₃ hp hρ he hk hx hy hQ hD hpoint
  have hh₀ : 0 < h := by linarith
  have hh₁ : 0 ≤ h-1 := by linarith
  have hh₂ : 0 ≤ h-2 := by linarith
  let t (z : ℝ × ℝ) := z.1+z.2-(a+b)
  let F (z : ℝ × ℝ) := h*(h-1)*|t z|^(h-2)*Q z
  let G (z : ℝ × ℝ) := h*t z*|t z|^(h-2)*D z
  have hF z : |F z| = h*(h-1)*(|t z|^(h-2)*|Q z|) := by
    unfold F
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h*(h-1)*|t z|^(h-2)),mul_assoc]
  have hG z : |G z| = h*(|t z|^(h-1)*|D z|) := by
    unfold G
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hh₀,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      show h-1=h-2+1 by ring, Real.rpow_add_of_nonneg (abs_nonneg _) hh₂ zero_le_one,
      Real.rpow_one]
    ring
  have ht x (hx' : x ∈ Icc (a-R) (a+R)) y (hy' : y ∈ Icc (b-R) (b+R)) :
      |t (x,y)| ≤ 2*R := by
    unfold t
    rw [abs_le]
    constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
  have hf := abs_rectangle_le F a b R (h*(h-1)*((2*R)^(h-2)*2)) hR
    (by unfold F t; fun_prop) (by
      intro x hx' y hy'
      rw [hF]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (Real.rpow_le_rpow (abs_nonneg _) (ht x hx' y hy') hh₂)
        ((hpoint x hx' y hy').2.1.trans (mul_le_of_le_one_right (by norm_num) (tail_spread_unit μ X x).2))
        (abs_nonneg _) (by positivity)) (by positivity))
  have hg := abs_rectangle_le G a b R (h*((2*R)^(h-1)*k)) hR
    (by unfold G t; fun_prop) (by
      intro x hx' y hy'
      rw [hG]
      have hp' : 0 < p := by linarith
      have hx₀ : 0 ≤ A x := (tail_spread_unit μ X x).1
      have hy₀ : 0 ≤ B y := (tail_spread_unit ν Y y).1
      have ha : (A x)^(1-1/p) ≤ 1 := Real.rpow_le_one hx₀ (tail_spread_unit μ X x).2
        (sub_nonneg.mpr ((div_le_one hp').2 (by linarith)))
      have hb' : (B y)^(1/p) ≤ 1 := Real.rpow_le_one hy₀ (tail_spread_unit ν Y y).2 (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (Real.rpow_le_rpow (abs_nonneg _) (ht x hx' y hy') hh₁)
        ((hpoint x hx' y hy').2.2.2.1.trans
          ((mul_le_of_le_one_right (by positivity) hb').trans (mul_le_of_le_one_right hk ha)))
        (abs_nonneg _) (by positivity)) hh₀.le)
  simp_rw [hF, intervalIntegral.integral_const_mul] at hf
  simp_rw [hG, intervalIntegral.integral_const_mul] at hg
  refine (abs_add_le _ _).trans ((add_le_add hf hg).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left hq (mul_nonneg hh₀.le hh₁))
    (mul_le_mul_of_nonneg_left hd hh₀.le)).trans_eq ?_
  dsimp only [C]
  field_simp
  ring

end
end WindowMerge
