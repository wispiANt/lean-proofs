module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

/-! Handling of "for all small ε". -/
open Filter Topology
namespace LargeT

/-- `p ε` for all small positive `ε` -/
def Sm (p : ℝ → Prop) : Prop := ∀ᶠ ε in 𝓝[>] (0:ℝ), p ε

theorem Sm.pos : Sm fun ε => 0 < ε := eventually_mem_nhdsWithin

theorem Sm.lin (K : ℝ) {q : ℝ} (hq : 0 < q) : Sm fun ε => K * ε ≤ q := by
  have h1 : Tendsto (fun ε : ℝ => K * ε) (𝓝 0) (𝓝 (K * 0)) := by
    exact (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at h1
  exact (h1.eventually (eventually_le_nhds hq)).filter_mono nhdsWithin_le_nhds

theorem Sm.and {p q : ℝ → Prop} (h1 : Sm p) (h2 : Sm q) : Sm fun ε => p ε ∧ q ε := Eventually.and h1 h2

theorem Sm.imp {p q : ℝ → Prop} (h1 : Sm p) (h : ∀ ε, p ε → q ε) : Sm q := Eventually.mono h1 h

theorem Sm.get {p : ℝ → Prop} (h : Sm p) : ∃ ε, 0 < ε ∧ p ε := (Sm.pos.and h).exists

/-- rescaling -/
theorem Sm.scale {p : ℝ → Prop} (h : Sm p) {K : ℝ} (hK : 0 < K) : Sm fun ε => p (K * ε) := by
  refine Tendsto.eventually (f := fun ε : ℝ => K * ε) ?_ h
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Sm.pos.imp fun ε hε => mul_pos hK hε⟩
  have h1 : Tendsto (fun ε : ℝ => K * ε) (𝓝 0) (𝓝 (K * 0)) := (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

theorem exp_le_two {x : ℝ} (h : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have := Real.exp_pos x
  nlinarith

end LargeT
