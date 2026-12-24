module

public import EvenHulls.Extrude
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The sliding lemma for a set `B ⊆ A`: moving a copy of `B` by `v` out of the convex set
`A` adds at most half the widths of `A` and `B` across `v`, times the length of `v`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open MeasureTheory Set
open EvenHulls (det dot frame frame_apply frame_area slice_interval length_projection_add area_generators)
open scoped ENNReal

abbrev Point := ℝ × ℝ

/-- Length of `v` times the width of `K` across `v`. -/
def wid (v : Point) (K : Set Point) : ℝ := volume.real ((fun x => det v x) '' K)

/-- The trapezoid of heights `y` reached with weight `τ`. -/
def trapezoid (α β γ δ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ (1 - p.2) * α + p.2 * γ ≤ p.1 ∧ p.1 ≤ (1 - p.2) * β + p.2 * δ}

theorem trapezoid_measurable (α β γ δ : ℝ) : MeasurableSet (trapezoid α β γ δ) := by
  refine IsClosed.measurableSet ?_
  simp only [trapezoid, ofPred_and]
  refine .inter ?_ (.inter ?_ (.inter ?_ ?_)) <;> exact isClosed_le (by fun_prop) (by fun_prop)

theorem trapezoid_volume {α β γ δ : ℝ} (h1 : α ≤ β) (h2 : γ ≤ δ) :
    volume (trapezoid α β γ δ) = ENNReal.ofReal ((β - α + (δ - γ)) / 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (trapezoid_measurable α β γ δ)]
  have e : (fun τ : ℝ => volume ((fun y : ℝ => (y, τ)) ⁻¹' trapezoid α β γ δ)) =
      (Icc (0:ℝ) 1).indicator fun τ => ENNReal.ofReal ((β - α) + τ * ((δ - γ) - (β - α))) := by
    funext τ
    by_cases h : τ ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem h, show (fun y : ℝ => (y, τ)) ⁻¹' trapezoid α β γ δ =
        Icc ((1 - τ) * α + τ * γ) ((1 - τ) * β + τ * δ) by
          ext y; exact ⟨fun h' => h'.2.2, fun h' => ⟨h.1, h.2, h'⟩⟩, Real.volume_Icc]
      congr 1; ring
    · rw [indicator_of_notMem h, show (fun y : ℝ => (y, τ)) ⁻¹' trapezoid α β γ δ = ∅ from
        eq_empty_of_forall_notMem fun y h' => h ⟨h'.1, h'.2.1⟩, measure_empty]
  rw [e, lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp [integral_id]; ring
  · exact (Continuous.integrableOn_Icc (by fun_prop))
  · refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun τ h => ?_)
    have : 0 ≤ (1 - τ) * (β - α) + τ * (δ - γ) :=
      add_nonneg (mul_nonneg (by linarith [h.2]) (by linarith)) (mul_nonneg h.1 (by linarith))
    simp only [Pi.zero_apply]; linarith

theorem fst_interval {K : Set Point} (hk : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ Prod.fst '' K = Icc a b := by
  have h := eq_Icc_of_connected_compact ((hc.linear_image (LinearMap.fst ℝ ℝ ℝ)).isConnected (hn.image _))
    (hk.image (LinearMap.fst ℝ ℝ ℝ).continuous_of_finiteDimensional)
  exact ⟨_, _, nonempty_Icc.mp (h ▸ hn.image _), h⟩

/-- Sliding in the direction of the second coordinate. -/
theorem slide_up {A B : Set Point} (hA : IsCompact A) (cA : Convex ℝ A) (hB : IsCompact B) (cB : Convex ℝ B)
    (nB : B.Nonempty) (hBA : B ⊆ A) {l : ℝ} (hl : 0 ≤ l) :
    volume.real (convexHull ℝ (A ∪ (fun x : Point => x + (0, l)) '' B)) ≤
      volume.real A + l * ((volume.real (Prod.fst '' A) + volume.real (Prod.fst '' B)) / 2) := by
  have nA := nB.mono hBA
  obtain ⟨α, β, h1, eA⟩ := fst_interval hA cA nA
  obtain ⟨γ, δ, h2, eB⟩ := fst_interval hB cB nB
  set C := convexHull ℝ (A ∪ (fun x : Point => x + (0, l)) '' B) with hC
  set Q := trapezoid α β γ δ
  have hB' : IsCompact ((fun x : Point => x + (0, l)) '' B) := hB.image (by fun_prop)
  have cB' : Convex ℝ ((fun x : Point => x + (0, l)) '' B) := by
    simpa only [add_comm] using cB.translate (0, l)
  have hCm : MeasurableSet C := by
    have : C = (fun p : (Point × Point) × ℝ => (1 - p.2) • p.1.1 + p.2 • p.1.2) ''
        ((A ×ˢ ((fun x : Point => x + (0, l)) '' B)) ×ˢ Icc (0:ℝ) 1) := by
      rw [hC, cA.convexHull_union cB' nA (nB.image _)]
      ext x
      rw [mem_convexJoin]
      constructor
      · rintro ⟨a, ha, b, hb, h⟩
        rw [segment_eq_image] at h
        obtain ⟨τ, hτ, rfl⟩ := h
        exact ⟨((a, b), τ), ⟨⟨ha, hb⟩, hτ⟩, rfl⟩
      · rintro ⟨⟨⟨a, b⟩, τ⟩, ⟨⟨ha, hb⟩, hτ⟩, rfl⟩
        exact ⟨a, ha, b, hb, by rw [segment_eq_image]; exact ⟨τ, hτ, rfl⟩⟩
    rw [this]
    exact (((hA.prod hB').prod isCompact_Icc).image (by fun_prop)).measurableSet
  have key : ∀ x ∈ C, ∃ a ∈ A, ∃ τ : ℝ, 0 ≤ τ ∧ x = a + (0, τ * l) ∧ (x.1, τ) ∈ Q := by
    intro x hx
    rw [hC, cA.convexHull_union cB' nA (nB.image _), mem_convexJoin] at hx
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, p, q, hp, hq, hpq, rfl⟩ := hx
    have ha' : a.1 ∈ Icc α β := eA ▸ mem_image_of_mem _ ha
    have hb' : b.1 ∈ Icc γ δ := eB ▸ mem_image_of_mem _ hb
    refine ⟨p • a + q • b, cA ha (hBA hb) hp hq hpq, q, hq, ?_, hq, by linarith, ?_, ?_⟩
    · ext <;> simp <;> ring
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero, show 1 - q = p by linarith]
      exact add_le_add (mul_le_mul_of_nonneg_left ha'.1 hp) (mul_le_mul_of_nonneg_left hb'.1 hq)
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero, show 1 - q = p by linarith]
      exact add_le_add (mul_le_mul_of_nonneg_left ha'.2 hp) (mul_le_mul_of_nonneg_left hb'.2 hq)
  have slice : ∀ y : ℝ, volume (Prod.mk y ⁻¹' C) ≤
      volume (Prod.mk y ⁻¹' A) + ENNReal.ofReal l * volume (Prod.mk y ⁻¹' Q) := by
    intro y
    by_cases hy : y ∈ Prod.fst '' A
    · obtain ⟨a, b, hab, hs⟩ := slice_interval hA cA hy
      have hy' : y ∈ Icc α β := eA ▸ hy
      have hQ1 : Prod.mk y ⁻¹' Q ⊆ Icc 0 1 := fun τ h => ⟨h.1, h.2.1⟩
      have fin : volume (Prod.mk y ⁻¹' Q) ≠ ⊤ :=
        ((measure_mono hQ1).trans_lt (by simp [Real.volume_Icc])).ne
      set V := (volume (Prod.mk y ⁻¹' Q)).toReal
      have hV : 0 ≤ V := ENNReal.toReal_nonneg
      have hsub : Prod.mk y ⁻¹' C ⊆ Icc a (b + l * V) := by
        intro z hz
        obtain ⟨w, hw, τ, hτ, e, hq⟩ := key (y, z) hz
        have e1 : y = w.1 := by simpa using congrArg Prod.fst e
        have e2 : z = w.2 + τ * l := by simpa using congrArg Prod.snd e
        have hw' : w.2 ∈ Icc a b := by
          rw [← hs]; show (y, w.2) ∈ A; rw [e1]; exact hw
        have hτV : τ ≤ V := by
          have : Icc 0 τ ⊆ Prod.mk y ⁻¹' Q := by
            intro x hx
            obtain ⟨-, q1, q2, q3⟩ := hq
            simp only at q1 q2 q3
            refine ⟨hx.1, hx.2.trans q1, ?_, ?_⟩ <;> simp only
            · rcases le_total α γ with h | h
              · nlinarith [mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.2 h)]
              · nlinarith [mul_nonneg hx.1 (sub_nonneg.2 h), hy'.1]
            · rcases le_total δ β with h | h
              · nlinarith [mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.2 h)]
              · nlinarith [mul_nonneg hx.1 (sub_nonneg.2 h), hy'.2]
          have := ENNReal.toReal_mono fin (measure_mono this)
          rwa [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hτ] at this
        rw [e2]
        exact ⟨by nlinarith [hw'.1, mul_nonneg hτ hl], by nlinarith [hw'.2, mul_le_mul_of_nonneg_right hτV hl]⟩
      refine (measure_mono hsub).trans ?_
      rw [hs, Real.volume_Icc, Real.volume_Icc, show b + l * V - a = (b - a) + l * V by ring,
        ENNReal.ofReal_add (sub_nonneg.2 hab) (mul_nonneg hl hV), ENNReal.ofReal_mul hl, ENNReal.ofReal_toReal fin]
    · have : Prod.mk y ⁻¹' C = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => hy ?_
        obtain ⟨w, hw, τ, -, e, -⟩ := key (y, z) hz
        exact ⟨w, hw, by simpa using (congrArg Prod.fst e).symm⟩
      rw [this, measure_empty]; exact bot_le
  have total : volume C ≤ volume A + ENNReal.ofReal l * volume Q := by
    have hm := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) (trapezoid_measurable α β γ δ)
    rw [Measure.volume_eq_prod, Measure.prod_apply hCm, Measure.prod_apply hA.measurableSet,
      Measure.prod_apply (trapezoid_measurable α β γ δ), ← lintegral_const_mul _ hm,
      ← lintegral_add_left (measurable_measure_prodMk_left hA.measurableSet)]
    exact lintegral_mono slice
  rw [trapezoid_volume h1 h2, ← ENNReal.ofReal_mul hl] at total
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA.measure_lt_top.ne, ENNReal.ofReal_ne_top⟩) total
  rw [ENNReal.toReal_add hA.measure_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hl (by linarith))] at h3
  rw [eA, eB, Real.volume_real_Icc_of_le h1, Real.volume_real_Icc_of_le h2]
  exact h3

/-- **Sliding lemma** for `B ⊆ A`. -/
theorem slide {A B : Set Point} (hA : IsCompact A) (cA : Convex ℝ A) (hB : IsCompact B) (cB : Convex ℝ B)
    (nB : B.Nonempty) (hBA : B ⊆ A) (v : Point) :
    volume.real (convexHull ℝ (A ∪ (fun x => x + v) '' B)) ≤ volume.real A + (wid v A + wid v B) / 2 := by
  by_cases h : v = 0
  · subst h
    have w : ∀ K, 0 ≤ wid 0 K := fun K => measureReal_nonneg
    simp only [add_zero, image_id', union_eq_self_of_subset_right hBA, cA.convexHull_eq]
    linarith [w A, w B]
  have he : 0 < dot v v := by
    have hn : v.1 ≠ 0 ∨ v.2 ≠ 0 := by by_contra! hh; exact h (Prod.ext hh.1 hh.2)
    simp only [dot, ← sq]
    rcases hn with h | h <;> positivity
  have hf := (frame v).continuous_of_finiteDimensional
  have ev : frame v v = (0, dot v v) := by rw [frame_apply]; simp [det, mul_comm]
  have := slide_up (hA.image hf) (cA.linear_image _) (hB.image hf) (cB.linear_image _) (nB.image _)
    (image_mono hBA) he.le
  have e1 : convexHull ℝ (frame v '' A ∪ (fun x : Point => x + (0, dot v v)) '' (frame v '' B)) =
      frame v '' convexHull ℝ (A ∪ (fun x => x + v) '' B) := by
    rw [LinearMap.image_convexHull, image_union, image_image, image_image]
    simp only [map_add, ev]
  have e2 : ∀ K : Set Point, volume.real (Prod.fst '' (frame v '' K)) = wid v K := by
    intro K; rw [image_image]; simp only [frame_apply]; rfl
  rw [e1, frame_area, frame_area, e2, e2, ← mul_add] at this
  exact le_of_mul_le_mul_left this he

end OddHulls.D
