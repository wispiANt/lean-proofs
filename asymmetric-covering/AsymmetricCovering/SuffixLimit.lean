module
public import AsymmetricCovering.SuffixFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The asymptotic reduction needs only prefix families at each fixed
outer code and slack. There is no uniformity requirement across codes. -/
public section
namespace AsymmetricCovering
open Filter Topology

theorem limit_of_prefix_families (R : ℕ) (b miss : ℕ → ℝ) (m : ℕ → ℕ)
    (hb : Tendsto b atTop (𝓝 (R.factorial : ℝ)))
    (hm : Tendsto miss atTop (𝓝 0))
    (hl : ∀ i, 0 < m i)
    (hf : ∀ i : ℕ, ∀ η : ℝ, 0 < η → η < 1/4 →
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 (miss i + 4 * m i * η / (1+η))) ∧
        ∀ᶠ t : ℕ in atTop, 0 ≤ e t ∧ PrefixFamily (m i * t) R
          (2^R * b i / (((m i * t : ℕ):ℝ)^R * (1-3*η)^R)) (e t)) :
    Tendsto (fun n : ℕ => (n : ℝ)^R * D n R / 2^n) atTop
      (𝓝 ((2 : ℝ)^R * R.factorial)) := by
  obtain ⟨C,_,hc⟩ := coarse_suffix R
  apply limit_of_repair_estimates R b miss m C hb hm
  intro δ hd hu i η he he' c hlt
  obtain ⟨e,het,hf'⟩ := hf i η he he'
  have hg := block_growth (m i) (hl i) δ hu
  have hr := block_ratio (m i) (hl i) δ hu
  have hδ := sub_pos.mpr hu
  have hη : 0 < 1-3*η := by linarith
  have hv := (tendsto_const_nhds (x := 2^R * b i)).div
    ((hr.pow R).mul_const ((1-3*η)^R)) (by positivity)
  have hw := hv.add ((het.comp hg).const_mul (C / δ^R))
  filter_upwards [hw.eventually_lt_const hlt,hg.eventually hf',
    hg.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ)] with n h₁ h₂ ht hn
  obtain ⟨k,hk,hk'⟩ := suffix_length (m i) (hl i) δ hd hu n
  refine lt_of_le_of_lt (finite_repair h₂.2 h₂.1 (hc k) hk hd hk') ?_
  simp only [Function.comp_apply,Pi.div_apply,div_pow] at h₁
  have hm' : 0 < m i * blockSize (m i) δ n := Nat.mul_pos (hl i) ht
  convert h₁ using 2
  field_simp

end AsymmetricCovering
