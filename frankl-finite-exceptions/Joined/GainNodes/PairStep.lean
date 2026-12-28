module

public import Joined.GainNodes.Compare
public import Joined.GainNodes.Masses
public import Joined.WindowPair.Experiment

@[expose] public section

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

set_option synthInstance.maxSize 256
namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton WindowPair.finsetMeasurable
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

open WindowPair (trialLaw trialSum trialU stateU PairWindow UData)

variable {N d k : ℕ} {v : Fin N → ℝ} {τ H R z u : ℝ} {P₁ P₂ : Finset (Fin N) → Prop}
  {f : Finset (Fin N) → ℝ}

/-- The distance of the two experiments. -/
def pairDist (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (d : ℕ) (R : ℝ) : ℝ :=
  leaveErr c₁ c₂ d R+8*Real.exp (-(d:ℝ)/80)

theorem leaveErr_nonneg (h : NodeOK N d 1 1 v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (hR : 0 ≤ R) (hH : R < H) : 0 ≤ leaveErr c₁ c₂ d R :=
  (abs_nonneg _).trans (window_compare h c₁ c₂ (E := fun _ => True) (z := 0) hR hH
    (by rw [abs_zero]; linarith))

/-- The pool at `z` as a function of the data `𝒰`. -/
def atTime {l : ℝ} (z : Set.Icc (-(2*R)) (2*R)) (y : UData N l R) : Finset (Fin N) := y.2 z

theorem atTime_event {l : ℝ} (z : Set.Icc (-(2*R)) (2*R)) (U : Finset (Fin N)) :
    MeasurableSet {y : UData N l R | atTime z y = U} := by
  have h : Measurable fun y : UData N l R => y.2 z := (measurable_pi_apply z).comp measurable_snd
  exact h (measurableSet_singleton U)

theorem pair_step (h : NodeOK N d 1 1 v τ H) (w : PairWindow d k N v 10 τ (rowRate d) R u)
    [IsProbabilityMeasure (trialLaw d k v 10 (rowRate d) u)]
    (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (k₁ : RowCoin c₁ d f) (k₂ : RowCoin c₂ d f)
    (hf : RowTest v f) (hz : |z| ≤ 2*R) (hL : u ≤ 2*H) (hs : 80*τ*u ≤ 1) (hH : R < H)
    (Q : Finset (Fin N) → Prop) :
    (WindowHomogeneous.pairLaw h.geo H c₁ c₂).real
        {x | z ≤ WindowHomogeneous.cutS h.geo H c₁ c₂ x}+
      fineGain (trialSum R f) (trialU R) (trialLaw d k v 10 (rowRate d) u) z ≤
      (WindowHomogeneous.pairLaw h.geo H c₁ c₂).real {x | Q (poolU h.geo x z)}+
      2*(WindowHomogeneous.pairLaw h.geo H c₁ c₂).real
        {x | z ≤ WindowHomogeneous.cutS h.geo H c₁ c₂ x ∧ ¬Q (poolU h.geo x z)}+
      4*pairDist c₁ c₂ d R := by
  haveI := pairLaw_prob h c₁ c₂
  have m := cut_measurable h c₁ c₂
  have e₀ := leaveErr_nonneg h c₁ c₂ w.R0 hH
  let z' : Set.Icc (-(2*R)) (2*R) := ⟨z,abs_le.mp hz⟩
  have hS' : Measurable (WindowHomogeneous.cutS h.geo H c₁ c₂) := by
    have := winS_measurable h.geo h.H_pos.le c₁ c₂
    rwa [show winS h.geo H c₁ c₂ = _ from funext (winS_full h.geo c₁ c₂)] at this
  refine trial_step (V := fun x => poolU h.geo x z) (W := atTime z')
    (WindowPair.trialSum_measurable w.R0) WindowPair.trialU_measurable hS' (atTime_event z')
    (fun U => poolU_event h.geo z (· = U)) (fun E => ?_) (fun E => ?_) Q
  · have a₁ := window_compare h c₁ c₂ (E := E) w.R0 hH hz
    have a₂ := split_compare h w c₁ c₂ k₁ k₂ hf (E := E) hz hL hs
    exact (abs_sub_le _ _ _).trans (add_le_add a₁ a₂)
  · refine (union_compare h w c₁ c₂ (E := E) hz hL hs).trans ?_
    unfold pairDist; linarith

end
end GainNodes
