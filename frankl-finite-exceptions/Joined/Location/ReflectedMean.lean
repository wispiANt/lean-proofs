module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Location

open Finset MeasureTheory

private theorem integral_threshold (R a : ℝ) (ha : 0 ≤ a) (hR : a ≤ R) :
    (∫ t in (0:ℝ)..R, if t ≤ a then (1:ℝ) else 0) = a := by
  change (∫ t in (0:ℝ)..R, Set.indicator {t | t ≤ a} (fun _ => (1:ℝ)) t) = a
  rw [intervalIntegral.integral_indicator ⟨ha,hR⟩, intervalIntegral.integral_const]
  simp

private theorem intervalIntegrable_threshold (R a : ℝ) :
    IntervalIntegrable (fun t => if t ≤ a then (1:ℝ) else 0) volume 0 R := by
  rw [intervalIntegrable_iff]
  apply ((integrableOn_const (C := (1:ℝ)) (hs := by exact measure_Ioc_lt_top.ne))).mono'
  · exact (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
  · exact ae_of_all _ fun t => by split_ifs <;> norm_num

/-- A finite law with small imbalance on every reflected interval has
small pairing with any bounded, odd function decreasing on positive inputs. -/
theorem odd_mean_of_reflected_intervals {Ω : Type*} (U : Finset Ω)
    (p X : Ω → ℝ) (F : ℝ → ℝ) (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hF : ∀ x > 0, 0 ≤ F x ∧ F x ≤ D)
    (hOdd : ∀ x, F (-x) = -F x)
    (hAnti : ∀ x y : ℝ, 0 < x → x ≤ y → F y ≤ F x)
    (hLaw : ∀ a ≥ 0,
      |∑ z ∈ U, p z * (if 0 < |X z| ∧ |X z| ≤ a then if 0 < X z then 1 else -1 else 0)| ≤ ε) :
    |∑ z ∈ U, p z*F (X z)| ≤ ε*D := by
  classical
  let sign (x : ℝ) := if 0 < x then (1:ℝ) else -1
  let a (z : Ω) := if X z = 0 then 0 else F |X z|
  have hb (z : Ω) : 0 ≤ a z ∧ a z ≤ D := by
    unfold a
    split_ifs with h
    · exact ⟨le_rfl,hD⟩
    · exact hF _ (abs_pos.mpr h)
  have hzero : F 0 = 0 := by simpa using (show F 0 = - F 0 → F 0 = 0 by intro h; linarith only [h]) (by simpa using hOdd 0)
  have ha (z : Ω) : F (X z) = sign (X z)*a z := by
    rcases lt_trichotomy (X z) 0 with h | h | h
    · simp [a,sign,h.ne,h.not_gt,abs_of_neg h,hOdd]
    · simp [a,h,hzero]
    · simp [a,sign,h,h.ne',abs_of_pos h]
  let K (t : ℝ) (z : Ω) := p z*sign (X z)*(if t ≤ a z then (1:ℝ) else 0)
  have hint (z : Ω) : IntervalIntegrable (fun t => K t z) volume 0 D :=
    (intervalIntegrable_threshold D (a z)).const_mul (p z*sign (X z))
  have hrep : (∑ z ∈ U, p z*F (X z)) = ∫ t in (0:ℝ)..D, ∑ z ∈ U, K t z := by
    rw [intervalIntegral.integral_finsetSum (fun z _ => hint z)]
    apply sum_congr rfl
    intro z _
    unfold K
    rw [intervalIntegral.integral_const_mul, integral_threshold D (a z) (hb z).1 (hb z).2, ha, mul_assoc]
  have hT (t : ℝ) (ht : 0 < t) : |∑ z ∈ U, K t z| ≤ ε := by
    let V := U.filter fun z => t ≤ a z
    by_cases hV : V.Nonempty
    · let J := V.image (fun z => |X z|)
      have hJ : J.Nonempty := hV.image _
      let r := J.max' hJ
      have hr := mem_image.mp (max'_mem J hJ)
      obtain ⟨z₀,hz₀,hr₀⟩ := hr
      have hV₀ := mem_filter.mp hz₀
      have hx₀ : X z₀ ≠ 0 := by
        intro h₀
        have h := hV₀.2
        simp [a,h₀] at h
        exact ht.not_ge h
      have hr_pos : 0 < r := by change 0 < J.max' hJ; rw [← hr₀]; exact abs_pos.mpr hx₀
      have he (z : Ω) (hz : z ∈ U) : t ≤ a z ↔ 0 < |X z| ∧ |X z| ≤ r := by
        constructor
        · intro h
          have hne : X z ≠ 0 := by
            intro hn
            have := h
            simp [a,hn] at this
            exact ht.not_ge this
          exact ⟨abs_pos.mpr hne, le_max' J _ (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,h⟩,rfl⟩)⟩
        · rintro ⟨hz₀,hzr⟩
          have hne := abs_pos.mp hz₀
          have h := hV₀.2
          simp only [a,hx₀,ite_false] at h
          simp only [a,hne,ite_false]
          exact h.trans (hAnti _ _ hz₀ (hzr.trans_eq hr₀.symm))
      have hEq : (∑ z ∈ U, K t z) =
          ∑ z ∈ U, p z * (if 0 < |X z| ∧ |X z| ≤ r then sign (X z) else 0) := by
        apply sum_congr rfl
        intro z hz
        simp only [K,he z hz]
        split_ifs <;> ring
      rw [hEq]
      exact hLaw r hr_pos.le
    · have hEq : (∑ z ∈ U, K t z) = 0 := sum_eq_zero fun z hz => by
        have hn : ¬ t ≤ a z := fun h => hV ⟨z,mem_filter.mpr ⟨hz,h⟩⟩
        simp [K,hn]
      simpa [hEq] using hε
  have hi : IntervalIntegrable (fun t => ∑ z ∈ U, K t z) volume 0 D :=
    by
      have hEq : (fun t => ∑ z ∈ U, K t z) = ∑ z ∈ U, (fun t => K t z) := by
        ext t
        rw [Finset.sum_apply]
      rw [hEq]
      exact IntervalIntegrable.sum U (fun z _ => hint z)
  rw [hrep]
  refine (intervalIntegral.abs_integral_le_integral_abs hD).trans ?_
  have hconst : IntervalIntegrable (fun _ : ℝ => ε) volume 0 D := intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hD hi.abs hconst
    (fun t ht => hT t ht.1)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm D] using h

end Location
