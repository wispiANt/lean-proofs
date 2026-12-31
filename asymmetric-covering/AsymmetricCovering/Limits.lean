module
public import AsymmetricCovering.AsymptoticLower
import Mathlib.Tactic.Linarith

/-! The analytic implication of the outer code estimates and the repair cost.
The hypotheses on the construction are explicit. -/
public section
namespace AsymmetricCovering
open Filter Topology

theorem limit_of_repair_estimates (R : ℕ) (b miss : ℕ → ℝ) (m : ℕ → ℕ) (C : ℝ)
    (hb : Tendsto b atTop (𝓝 (R.factorial : ℝ)))
    (hm : Tendsto miss atTop (𝓝 0))
    (repair : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ i : ℕ, ∀ η : ℝ, 0 < η → η < 1/4 →
      ∀ c : ℝ, 2^R * b i / ((1-δ)^R * (1-3*η)^R) +
        C / δ^R * (miss i + 4 * m i * η / (1+η)) < c →
      ∀ᶠ n : ℕ in atTop, (n : ℝ)^R * D n R / 2^n < c) :
    Tendsto (fun n : ℕ => (n : ℝ)^R * D n R / 2^n) atTop
      (𝓝 ((2 : ℝ)^R * R.factorial)) := by
  apply tendsto_order.mpr
  refine ⟨eventually_lower R, ?_⟩
  intro c hc
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hδ : Tendsto (fun x : ℝ => (2:ℝ)^R * R.factorial / (1-x)^R) (𝓝[>] 0)
      (𝓝 ((2:ℝ)^R * R.factorial)) := by
    have h := (tendsto_const_nhds (x := (2:ℝ)^R * R.factorial)).div
      (((tendsto_const_nhds (x := (1:ℝ))).sub hx).pow R) (by simp)
    simpa [Pi.div_def] using h
  obtain ⟨δ,hδ0,hδ1,hcδ⟩ := (hpos.and ((hx.eventually_lt_const zero_lt_one).and
    (hδ.eventually_lt_const hc))).exists
  have hi := ((hb.const_mul ((2 : ℝ)^R)).div_const ((1-δ)^R)).add (hm.const_mul (C/δ^R))
  obtain ⟨i,hi'⟩ := (hi.eventually_lt_const (show _ < c by simpa using hcδ)).exists
  have hd : (1-δ)^R ≠ 0 := pow_ne_zero _ (sub_pos.mpr hδ1).ne'
  have h₁ := (tendsto_const_nhds (x := 2^R * b i)).div
    ((((tendsto_const_nhds (x := (1:ℝ))).sub (hx.const_mul 3)).pow R).const_mul ((1-δ)^R))
      (by simpa using hd)
  have h₂ := (hx.const_mul (4 * (m i : ℝ))).div (tendsto_const_nhds.add hx (a := (1:ℝ)))
    (by norm_num)
  have h₃ := h₁.add ((tendsto_const_nhds.add h₂ (a := miss i)).const_mul (C / δ^R))
  obtain ⟨η,hη,hη',hcη⟩ := (hpos.and ((hx.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).and
    (h₃.eventually_lt_const (show _ < c by simpa using hi')))).exists
  exact repair δ hδ0 hδ1 i η hη hη' c hcη

end AsymmetricCovering
