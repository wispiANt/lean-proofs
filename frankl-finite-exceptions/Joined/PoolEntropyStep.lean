module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Joined.EntropyLemmas
public import Joined.PoolThreshold

@[expose] public section

open Finset Set InformationTheory
open scoped BigOperators

namespace WindowCompare

private theorem pool_divergence_eq_klFun {a : ℝ} (ha : 0 < a) (p : ℝ) :
    poolDivergence p a = a * klFun (p/a) := by
  unfold poolDivergence klFun
  field_simp
  ring

private theorem pool_divergence_nonnegative {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    0 ≤ poolDivergence p a := by
  rw [pool_divergence_eq_klFun ha]
  exact mul_nonneg ha.le (klFun_nonneg (div_nonneg hp ha.le))

private theorem pool_divergence_add_le {p a d : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hd : 0 ≤ d) :
    poolDivergence (p+d) (a+d) ≤ poolDivergence p a := by
  let f (b : Bool) := if b then p else d
  let g (b : Bool) := if b then a else d
  have h := entropy_log_sum (univ : Finset Bool) f g
    (fun b _ => by cases b <;> simp [f, hp, hd])
    (fun b _ => by cases b <;> simp [g, ha.le, hd])
    (fun b _ => by cases b <;> simp [f, g, ha])
  unfold relativeEntropy at h
  rw [show (univ : Finset Bool) = {false,true} by decide] at h
  simp [f, g, Real.log_div_self] at h
  have hh : (p+d) * Real.log ((p+d)/(a+d)) ≤ p * Real.log (p/a) := by
    simpa only [add_comm p d, add_comm a d] using h
  unfold poolDivergence
  linarith only [hh]

private theorem pool_divergence_convex {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Ici 0) (fun p => poolDivergence p a) := by
  simp only [pool_divergence_eq_klFun ha]
  apply ConvexOn.smul ha.le
  have h := convexOn_klFun.comp_linearMap ((1 / a) • LinearMap.id (R := ℝ) (M := ℝ))
  have hs : Ici (0 : ℝ) ⊆ ((1 / a) • LinearMap.id (R := ℝ) (M := ℝ)) ⁻¹' Ici 0 := by
    intro x hx
    simpa [div_eq_mul_inv, mul_comm] using div_nonneg hx ha.le
  have he : (fun p : ℝ => klFun (p/a)) =
      klFun ∘ ((1 / a) • LinearMap.id (R := ℝ) (M := ℝ)) := by
    funext p
    simp [div_eq_mul_inv, mul_comm]
  change ConvexOn ℝ (Ici 0) (fun p => klFun (p/a))
  rw [he]
  exact h.subset hs (convex_Ici _)

private theorem pool_divergence_at_equal (a : ℝ) : poolDivergence a a = 0 := by
  simp [poolDivergence, Real.log_div_self, sub_eq_add_neg]

private theorem pool_divergence_le_square {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    poolDivergence p a ≤ (p-a)^2 / a := by
  rcases hp.eq_or_lt with h | hp
  · rw [← h, poolDivergence]
    field_simp
    <;> ring_nf
    <;> simp
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp ha)) hp.le
    refine (show poolDivergence p a ≤ p * (p/a-1) - p + a by unfold poolDivergence; linarith).trans ?_
    apply le_of_eq
    field_simp
    ring

private theorem pool_divergence_ge_square {a p u : ℝ} (ha : 0 < a) (hp : 0 ≤ p)
    (hau : a ≤ u) (hpu : p ≤ u) :
    (p-a)^2 / (2*u) ≤ poolDivergence p a := by
  have hu := ha.trans_le hau
  let F (t : ℝ) := poolDivergence t a - (t-a)^2 / (2*u)
  have hF : Continuous F := by dsimp [F]; simp only [pool_divergence_eq_klFun ha]; fun_prop
  have hder (t : ℝ) (ht : 0 < t) :
      HasDerivAt F (Real.log (t/a) - (t-a)/u) t := by
    simp only [F, pool_divergence_eq_klFun ha]
    have h := (((hasDerivAt_klFun (div_pos ht ha).ne').comp t
      ((hasDerivAt_id t).div_const a)).const_mul a).sub
      ((((hasDerivAt_id t).sub_const a).pow 2).div_const (2*u))
    apply h.congr_deriv
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp
    <;> ring
  have hFa : F a = 0 := by simp [F, pool_divergence_at_equal]
  rcases le_total a p with hap | hpa
  · have hm : MonotoneOn F (Icc a p) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hF.continuousOn
        (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        exact (hder t (ha.trans ht.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have ht₀ := ha.trans ht.1
        have h₁ := Real.log_le_sub_one_of_pos (div_pos ha ht₀)
        have hl : Real.log (a/t) = -Real.log (t/a) := by
          rw [Real.log_div ha.ne' ht₀.ne', Real.log_div ht₀.ne' ha.ne']
          ring
        rw [hl] at h₁
        have h₂ : (t-a)/u ≤ (t-a)/t :=
          div_le_div_of_nonneg_left (by linarith [ht.1]) ht₀ (ht.2.le.trans hpu)
        rw [(hder t ht₀).deriv]
        have he : (t-a)/t = 1 - a/t := by field_simp
        linarith
    have hh := hm (show a ∈ Icc a p from ⟨le_rfl,hap⟩) ⟨hap,le_rfl⟩ hap
    rw [hFa] at hh
    exact sub_nonneg.mp hh
  · have hm : AntitoneOn F (Icc p a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hF.continuousOn
        (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        exact (hder t (hp.trans_lt ht.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have ht₀ := hp.trans_lt ht.1
        have h₁ := Real.log_le_sub_one_of_pos (div_pos ht₀ ha)
        have h₂ : (a-t)/u ≤ (a-t)/a :=
          div_le_div_of_nonneg_left (by linarith [ht.2]) ha hau
        rw [(hder t ht₀).deriv]
        rw [show (a-t)/a = 1-t/a by field_simp] at h₂
        rw [sub_div] at h₂ ⊢
        linarith
    have hh := hm (show p ∈ Icc p a from ⟨le_rfl,hpa⟩) ⟨hpa,le_rfl⟩ hpa
    rw [hFa] at hh
    exact sub_nonneg.mp hh


theorem pool_threshold_step_cost {a b u p : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hab : a ≤ b) (hb : b ≤ u / 2) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    let v := coupledPoolThreshold a b u p
    poolDivergence v b + poolDivergence (u-v) (u-b) ≤
      5 * (poolDivergence p a + poolDivergence (1-p) (1-a)) := by
  let v := coupledPoolThreshold a b u p
  have hb₀ := ha.trans_le hab
  have hu : 0 < u := by linarith
  have hub : 0 < u-b := by linarith
  have ⟨hv,hvu⟩ := coupled_pool_threshold_bounds (a := a) (b := b) (p := p) hu.le
  have hx : 0 ≤ b+p-a := by linarith
  have hclip : v = min u (b+p-a) := max_eq_right (le_min hu.le hx)
  have hδ := pool_divergence_add_le hp ha (sub_nonneg.mpr hab)
  have hshift : poolDivergence (b+p-a) b ≤ poolDivergence p a := by
    convert hδ using 2 <;> ring
  have hfirst : poolDivergence v b ≤ poolDivergence p a := by
    refine le_trans ?_ hshift
    have hc := pool_divergence_convex hb₀
    by_cases h : b ≤ b+p-a
    · have hh : v ∈ Icc b (b+p-a) := by rw [hclip]; exact ⟨le_min (by linarith) h, min_le_right ..⟩
      have ht := hc.le_max_of_mem_Icc hb₀.le hx hh
      rwa [pool_divergence_at_equal, max_eq_right (pool_divergence_nonnegative hb₀ hx)] at ht
    · have hh : v ∈ Icc (b+p-a) b := by
        rw [hclip, min_eq_right (by linarith)]
        exact ⟨le_rfl, le_of_not_ge h⟩
      have ht := hc.le_max_of_mem_Icc hx hb₀.le hh
      rwa [pool_divergence_at_equal, max_eq_left (pool_divergence_nonnegative hb₀ hx)] at ht
  have hlow := pool_divergence_ge_square hb₀ hv (by linarith) hvu
  have hhigh := pool_divergence_le_square hub (sub_nonneg.mpr hvu)
  have hratio : 1/(u-b) ≤ 4/(2*u) := by
    apply (div_le_div_iff₀ hub (by positivity : 0 < 2*u)).mpr
    linarith
  have hh := mul_le_mul_of_nonneg_left hratio (sq_nonneg (v-b))
  have hsecond : poolDivergence (u-v) (u-b) ≤ 4 * poolDivergence v b := by
    calc
      _ ≤ (u-v-(u-b))^2 / (u-b) := hhigh
      _ = (v-b)^2 * (1/(u-b)) := by ring
      _ ≤ (v-b)^2 * (4/(2*u)) := hh
      _ ≤ _ := by rw [show (v-b)^2 * (4/(2*u)) = 4 * ((v-b)^2 / (2*u)) by ring]; linarith
  have hnonneg := pool_divergence_nonnegative (sub_pos.mpr ha₁) (sub_nonneg.mpr hp₁)
  change poolDivergence v b + poolDivergence (u-v) (u-b) ≤ _
  linarith

end WindowCompare
