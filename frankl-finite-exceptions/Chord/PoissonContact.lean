module

public import Chord.IntensityApproximation

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Chord

open IntensityApproximation

private theorem trim_mono (ν : Measure ℝ) : Monotone (trim ν) := by
  intro n k h
  have hc : cutoff k ≤ cutoff n := by
    unfold cutoff
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr h) 1)
  exact Measure.restrict_mono (Ioi_subset_Ioi hc) le_rfl

theorem poisson_contact_of_truncated_tests {ν : Measure ℝ}
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (hpos : 0 < moment ν) {φ : ℝ → ℝ} (hφ : Measurable φ) {p : ℝ}
    (hφ₀ : ∀ w ∈ Ioc 0 1, φ w ∈ Icc (0 : ℝ) 1) (_hp : p ∈ Icc 0 1)
    (htest : ∀ n : ℕ, 0 < moment (trim ν n) → ∀ w ∈ Ioc 0 1,
      φ w ≤ p-((∫ v, p-φ v ∂trim ν n)/moment (trim ν n))*w) :
    ∃ L : ℝ, (∀ w ∈ Ioc 0 1, φ w ≤ p-L*w) ∧ ∀ᵐ w ∂ν, φ w = p-L*w := by
  let x (n : ℕ) := moment (trim ν n)
  let L (n : ℕ) := (∫ w, p-φ w ∂trim ν n)/x n
  have hm : Tendsto x atTop (𝓝 (moment ν)) :=
    tendsto_integral_trim (hs.mono fun _ h => h.1) hν
  obtain ⟨n₀,hn₀⟩ := (hm.eventually (Ioi_mem_nhds hpos)).exists
  have hmono : Monotone x := fun n k h =>
    integral_mono_measure (trim_mono ν h)
      (ae_restrict_of_ae (hs.mono fun _ h => h.1.le))
      (hν.mono_measure Measure.restrict_le_self)
  have hcontact (n : ℕ) (hn : 0 < x n) :
      ∀ᵐ w ∂trim ν n, φ w = p-L n*w := by
    let := trim_finite hν n
    have hR : Integrable (fun w : ℝ => w) (trim ν n) := hν.mono_measure Measure.restrict_le_self
    have hS : ∀ᵐ w ∂trim ν n, w ∈ Ioc (0 : ℝ) 1 := ae_restrict_of_ae hs
    have hI : Integrable φ (trim ν n) := (integrable_const (1 : ℝ)).mono_nonneg
      hφ.aestronglyMeasurable (hS.mono fun w hw => (hφ₀ w hw).1)
      (hS.mono fun w hw => (hφ₀ w hw).2)
    have hL : Integrable (fun w : ℝ => p-L n*w) (trim ν n) :=
      (integrable_const p).sub (hR.const_mul (L n))
    apply (integral_eq_iff_of_ae_le hI hL (hS.mono (htest n hn))).mp
    rw [integral_sub (integrable_const _) (hR.const_mul _), integral_const_mul,
      show (∫ w, w ∂trim ν n) = x n from rfl]
    have he : L n*x n = (∫ w, p-φ w ∂trim ν n) := div_mul_cancel₀ _ hn.ne'
    rw [he,integral_sub (integrable_const _) hI,sub_sub_cancel]
  have hL (n : ℕ) (hn : n₀ ≤ n) : L n = L n₀ := by
    have hh := ae_mono (trim_mono ν hn) (hcontact n (hn₀.trans_le (hmono hn)))
    have he : ∀ᵐ w ∂trim ν n₀, L n*w = L n₀*w := by
      filter_upwards [hh,hcontact n₀ hn₀] with w h₁ h₂
      linarith only [h₁,h₂]
    have he' := integral_congr_ae he
    rw [integral_const_mul,integral_const_mul,show (∫ w, w ∂trim ν n₀) = x n₀ from rfl] at he'
    exact mul_right_cancel₀ hn₀.ne' he'
  have hA (n : ℕ) : ∀ᵐ w ∂ν, cutoff (n₀+n) < w → φ w = p-L n₀*w := by
    have hn : n₀ ≤ n₀+n := Nat.le_add_right n₀ n
    have hh := hcontact (n₀+n) (hn₀.trans_le (hmono hn))
    rw [hL _ hn] at hh
    exact (ae_restrict_iff' measurableSet_Ioi).mp hh
  refine ⟨L n₀,htest n₀ hn₀,?_⟩
  filter_upwards [hs,ae_all_iff.mpr hA] with w hw hcontact'
  have ht : Tendsto (fun n => cutoff (n₀+n)) atTop (𝓝 0) :=
    tendsto_cutoff.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n n₀) tendsto_id)
  obtain ⟨n,hn⟩ := (ht.eventually (Iio_mem_nhds hw.1)).exists
  exact hcontact' n hn

end Chord
