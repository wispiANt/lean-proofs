module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set

namespace Chord

theorem strict_adjacent_ratio_secants {D : Set ℝ} (hD : Convex ℝ D)
    {f g f' g' : ℝ → ℝ}
    (hf : ∀ t ∈ D, HasDerivAt f (f' t) t) (hg : ∀ t ∈ D, HasDerivAt g (g' t) t)
    (hm : StrictMonoOn (fun t => f' t/g' t) D)
    (hg' : ∀ t ∈ D, 0 < g' t) (hg₁ : StrictMonoOn g D)
    {a b c : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hab : a < b) (hbc : b < c) :
    (f b-f a)/(g b-g a) < (f c-f b)/(g c-g b) := by
  have hsub₁ := hD.ordConnected.out ha hb
  have hsub₂ := hD.ordConnected.out hb hc
  have secant_at {x y : ℝ} (hxy : x < y) (hsub : Icc x y ⊆ D) :
      ∃ z ∈ Ioo x y, (f y-f x)/(g y-g x) = f' z/g' z := by
    have hf₁ : ContinuousOn f (Icc x y) := fun t ht =>
      (hf t (hsub ht)).continuousAt.continuousWithinAt
    have hg₁' : ContinuousOn g (Icc x y) := fun t ht =>
      (hg t (hsub ht)).continuousAt.continuousWithinAt
    obtain ⟨z,hz,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hxy hf₁
      (fun t ht => hf t (hsub (Ioo_subset_Icc_self ht))) g g' hg₁'
      (fun t ht => hg t (hsub (Ioo_subset_Icc_self ht)))
    have hx : x ∈ D := hsub ⟨le_rfl,hxy.le⟩
    have hy : y ∈ D := hsub ⟨hxy.le,le_rfl⟩
    have hz' := hsub (Ioo_subset_Icc_self hz)
    exact ⟨z,hz,(div_eq_div_iff (sub_pos.mpr (hg₁ hx hy hxy)).ne'
      (hg' z hz').ne').mpr (by simpa only [mul_comm] using he.symm)⟩
  obtain ⟨z,hz,he⟩ := secant_at hab hsub₁
  obtain ⟨w,hw,he'⟩ := secant_at hbc hsub₂
  rw [he, he']
  exact hm (hsub₁ (Ioo_subset_Icc_self hz)) (hsub₂ (Ioo_subset_Icc_self hw))
    (hz.2.trans hw.1)

theorem three_weight_coefficients {D : Set ℝ} (hD : Convex ℝ D)
    {f g f' g' : ℝ → ℝ}
    (hf : ∀ t ∈ D, HasDerivAt f (f' t) t) (hg : ∀ t ∈ D, HasDerivAt g (g' t) t)
    (hmono : StrictMonoOn (fun t => f' t/g' t) D)
    (hg' : ∀ t ∈ D, 0 < g' t)
    (hgpos : ∀ t ∈ D, 0 < g t)
    (hfmono : StrictMonoOn f D) (hgmono : StrictMonoOn g D)
    {l u : ℝ} (hl : l ∈ D) (hu : u ∈ D) (hlu : l < u)
    (hel : f l/g l < f' l/g' l) :
    ∃ c₁ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ t ∈ D, 0 ≤ ((t-l)*(t-u)) * (c₁*f t+c₃-g t) := by
  let c₁ := (g u-g l)/(f u-f l)
  let c₃ := g l-c₁*f l
  have hfd : 0 < f u-f l := sub_pos.mpr (hfmono hl hu hlu)
  have hgd : 0 < g u-g l := sub_pos.mpr (hgmono hl hu hlu)
  have hc₁ : 0 < c₁ := div_pos hgd hfd
  have hmul : c₁*(f u-f l) = g u-g l := div_mul_cancel₀ _ hfd.ne'
  have hsub := hD.ordConnected.out hl hu
  obtain ⟨z,hz,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hlu
    (fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hf t (hsub (Ioo_subset_Icc_self ht))) g g'
    (fun t ht => (hg t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hg t (hsub (Ioo_subset_Icc_self ht)))
  have hz' := hsub (Ioo_subset_Icc_self hz)
  have hsl : f' z/g' z = (f u-f l)/(g u-g l) :=
    (div_eq_div_iff (hg' z hz').ne' hgd.ne').mpr (by simpa only [mul_comm] using he)
  have hratio := hel.trans ((hmono hl hz' hz.1).trans_eq hsl)
  have hcross := (div_lt_div_iff₀ (hgpos l hl) hgd).mp hratio
  have hc₃ : 0 < c₃ := by
    apply sub_pos.mpr
    dsimp [c₁]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hfd]
    linarith only [hcross]
  refine ⟨c₁,hc₁,c₃,hc₃, fun t ht => ?_⟩
  have hsec {a b c : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hab : a < b) (hbc : b < c) :=
    strict_adjacent_ratio_secants hD hf hg hmono hg' hgmono ha hb hc hab hbc
  rcases lt_trichotomy t l with htl | rfl | hlt
  · have h := hsec ht hl hu htl hlu
    have h' := (div_lt_div_iff₀ (sub_pos.mpr (hgmono ht hl htl)) hgd).mp h
    have hg : c₁*(f l-f t) < g l-g t := by
      dsimp [c₁]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hfd]
      nlinarith only [h']
    have hh : c₁*f t+c₃-g t ≥ 0 := by dsimp [c₃]; nlinarith only [hg]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) hh
  · simp
  · rcases lt_trichotomy t u with htu | rfl | hut
    · have h := hsec hl ht hu hlt htu
      have h' := (div_lt_div_iff₀ (sub_pos.mpr (hgmono hl ht hlt))
        (sub_pos.mpr (hgmono ht hu htu))).mp h
      have h'' : (f t-f l)*(g u-g l) < (f u-f l)*(g t-g l) := by nlinarith only [h']
      have hg : c₁*(f t-f l) < g t-g l := by
        dsimp [c₁]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hfd]
        nlinarith only [h'']
      have hh : c₁*f t+c₃-g t ≤ 0 := by dsimp [c₃]; nlinarith only [hg]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlt.le) (sub_nonpos.mpr htu.le)) hh
    · simp
    · have h := hsec hl hu ht hlu hut
      have h' := (div_lt_div_iff₀ hgd (sub_pos.mpr (hgmono hu ht hut))).mp h
      have hg : g t-g u < c₁*(f t-f u) := by
        dsimp [c₁]
        rw [div_mul_eq_mul_div, lt_div_iff₀ hfd]
        nlinarith only [h']
      have hh : 0 ≤ c₁*f t+c₃-g t := by
        dsimp [c₃]
        nlinarith only [hg,hmul]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr hut.le)) hh

end Chord
