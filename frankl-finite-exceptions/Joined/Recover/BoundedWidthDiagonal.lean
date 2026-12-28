module

public import Joined.Window.Diagonal

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- A single slow choice enforces the finite price thresholds and the
vanishing sampling errors simultaneously. -/
theorem exists_slow_price_diagonal (P : ℕ → ℕ → Prop) (x : ℕ → ℕ → ℝ)
    (hP : ∀ k, ∀ᶠ i in atTop, P k i) (hx : ∀ k, Tendsto (x k) atTop (𝓝 0)) :
    ∃ B : ℕ → ℕ, (∀ i, 2 ≤ B i) ∧ Tendsto B atTop atTop ∧
      (∀ᶠ i in atTop, P (B i) i) ∧ Tendsto (fun i => x (B i) i) atTop (𝓝 0) := by
  classical
  have hN (k : ℕ) : ∃ N, ∀ i ≥ N, P (k+2) i ∧ |x (k+2) i| ≤ 1/((k : ℝ)+1) := by
    have hX := (Metric.tendsto_nhds.mp (hx (k+2)) (1/((k : ℝ)+1)) (by positivity)).mono
      (fun i hi => by simpa only [Real.dist_eq,sub_zero] using hi.le)
    exact eventually_atTop.mp ((hP (k+2)).and hX)
  choose N h using hN
  let k (i : ℕ) := Nat.findGreatest (fun k => N k ≤ i) i
  let B (i : ℕ) := k i+2
  have hK : Tendsto k atTop atTop := tendsto_atTop.mpr fun M =>
    eventually_atTop.mpr ⟨max M (N M),fun i hi =>
      Nat.le_findGreatest ((le_max_left _ _).trans hi) ((le_max_right _ _).trans hi)⟩
  have hEv : ∀ᶠ i in atTop, P (B i) i ∧ |x (B i) i| ≤ 1/((k i : ℝ)+1) :=
    eventually_atTop.mpr ⟨N 0,fun i hi =>
      h (k i) i (Nat.findGreatest_spec (P := fun k => N k ≤ i) (Nat.zero_le i) hi)⟩
  have hB : Tendsto B atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall fun i => Nat.le_add_right _ _) hK
  refine ⟨B,fun i => Nat.le_add_left _ _,hB,hEv.mono fun _ hi => hi.1,?_⟩
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' (tendsto_one_div_add_atTop_nhds_zero_nat.comp hK)
      (Eventually.of_forall fun _ => abs_nonneg _) (hEv.mono fun _ h => h.2))

end Window.Recover
