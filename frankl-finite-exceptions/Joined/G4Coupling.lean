module

public import Joined.BridgeBlockWeights
public import Joined.RecursiveCoupling
public import Joined.SectionCoupling
public import Joined.Window.Parameters

@[expose] public section

/-! The no-ends specialization of the Gaussian coupling in §6.1. -/

open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal

noncomputable section

namespace Diffuse

theorem G4_sampling_rates (s : Window.Sequence) (hs : s.Base) :
    ∀ᶠ i in atTop,
      let a := s.params i
      8 ≤ a.r ∧ 1 ≤ a.d ∧ a.d ≤ a.n ∧ 1/(a.r:ℝ) ≤ a.p ∧ a.p ≤ 2/(a.r:ℝ) := by
  have hθ := hs.2.2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hR := hs.2.1.eventually_ge_atTop 8
  filter_upwards [hθ,hR] with i hi hri
  let a := s.params i
  change 8 ≤ a.r at hri
  have hValid : a.Valid := (hs.1 i).1
  have hu : 0 ≤ a.u := (hs.1 i).2.2.1
  have hh := Window.rate_bound hValid hu
  have hr : 0 < (a.r:ℝ) := by exact_mod_cast (show 0 < a.r by have := hValid.1; omega)
  have hrd : 1 ≤ a.d := by
    by_contra! hd
    have hd₀ : a.d = 0 := by omega
    have hn : 0 < a.n := by have := hValid.2.1; have := hValid.2.2; omega
    have he : (a.u : ℤ) = -(a.n:ℤ) := by simp [Window.Parameters.u,hd₀]
    have hu₀ : 0 ≤ a.u := hu
    rw [he] at hu₀
    have hn' : (0:ℤ) < a.n := by exact_mod_cast hn
    omega
  refine ⟨hri,hrd,(Nat.le_add_left _ _).trans hValid.2.2,?_ ,?_⟩
  · rw [div_le_iff₀ hr,mul_comm,hh.2.2.2]
    linarith only [hh.1]
  · rw [le_div_iff₀ hr,mul_comm,hh.2.2.2]
    change a.θ < 1 at hi
    linarith only [hi,hh.2.1]

theorem G4_bridge_laws (s : Window.Sequence) (hs : s.Base) :
    ∃ C > 0, ∃ μ : (i : ℕ) → Measure (Finset (Fin (s.params i).n) × Vec (s.params i).n),
      ∀ᶠ i in atTop,
        let a := s.params i
        IsUniformSlice (k := a.d) ((μ i).map Prod.fst) ∧
        (μ i).map Prod.snd = stdGaussian (Vec a.n) ∧
        ∀ x ≥ 1, (μ i) {z | ∃ j ≤ a.n, C*(x+bridgeEdgeLog a.n a.r j) <
             |bridgeError a.p z.1 z.2 j|} ≤ ENNReal.ofReal (C*Real.exp (-x)) := by
  obtain ⟨C,hC,h⟩ := recursive_coupling
  refine ⟨C,hC,?_⟩
  let Q (i : ℕ) (μ : Measure (Finset (Fin (s.params i).n) × Vec (s.params i).n)) : Prop :=
    let a := s.params i
    IsUniformSlice (k := a.d) (μ.map Prod.fst) ∧ μ.map Prod.snd = stdGaussian (Vec a.n) ∧
    ∀ x ≥ 1, μ {z | ∃ j ≤ a.n, C*(x+bridgeEdgeLog a.n a.r j) <
          |bridgeError a.p z.1 z.2 j|} ≤ ENNReal.ofReal (C*Real.exp (-x))
  have hQ : ∀ᶠ i in atTop, ∃ μ, Q i μ := by
    filter_upwards [G4_sampling_rates s hs] with i hi
    let a := s.params i
    obtain ⟨hr,hk,hkM,h₀,h₁⟩ := hi
    change 8 ≤ a.r at hr
    have hr₀ : (0:ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
    have hrate : 1/(2*(a.r:ℝ)) ≤ a.p := (one_div_le_one_div_of_le hr₀ (by linarith)).trans h₀
    exact h a.r a.d a.n hr hk hkM hrate h₁
  classical
  let μ (i : ℕ) : Measure (Finset (Fin (s.params i).n) × Vec (s.params i).n) :=
    if h : ∃ μ, Q i μ then Classical.choose h else 0
  refine ⟨μ,?_⟩
  filter_upwards [hQ] with i hi
  change Q i (μ i)
  simpa only [μ,dite_eq_left hi] using Classical.choose_spec hi

end Diffuse
