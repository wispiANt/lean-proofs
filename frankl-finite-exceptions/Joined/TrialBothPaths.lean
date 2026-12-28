module

public import Joined.TrialForwardPath
public import Joined.TrialPartsExchange

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_both_paths (M decay : ℝ) :
    ∃ H : ℝ, ∀ (weight : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight weight v M decay →
    0 ≤ H ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a b k m x y r t n₁ n₂ : ℕ) (i j : ℤ)
    (_hx : (x : ℤ) = a+i) (_hy : (y : ℤ) = b+j)
    (_hr : (r : ℤ) = k-i) (_ht : (t : ℤ) = m-j)
    (P η : ℝ) (_hP : 1 ≤ P) (_hη : 0 < η)
    (_ha : TrialBand (Fintype.card α) n₁ a b x y η P)
    (_hb : TrialBand (Fintype.card β) n₂ k m r t η P)
    (f g : Finset α → Finset β → ℝ) (mask tag : Finset α → Finset β → Bool)
    (c : α → ℝ) (_hc : ∑ u : α, c u = 0) (d : β → ℝ) (_hd : ∑ u : β, d u = 0)
    (L R T : ℝ) (_hL : 0 ≤ L) (_hR : 0 ≤ R) (_hT : 0 ≤ T)
    (_hR' : R ≤ 1) (_hT' : T ≤ 1) (_hcL : ∀ u, |c u| ≤ L) (_hdL : ∀ u, |d u| ≤ L)
    (_hf : ∀ X ∈ powersetCard x univ, ∀ U ∈ powersetCard r univ,
      |f X U| ≤ if mask X U then (1 : ℝ) else 0)
    (_hm : (𝔼 X ∈ powersetCard x univ, 𝔼 U ∈ powersetCard r univ,
      if mask X U then (1 : ℝ) else 0) ≤ R^4)
    (_hg : ∀ Y ∈ powersetCard y univ, ∀ V ∈ powersetCard t univ,
      |g Y V| ≤ if tag Y V then (1 : ℝ) else 0)
    (_htg : (𝔼 Y ∈ powersetCard y univ, 𝔼 V ∈ powersetCard t univ,
      if tag Y V then (1 : ℝ) else 0) ≤ T^4)
    (base u w : ℝ × ℝ) (_hu : ‖u‖ = 1) (_hw : ‖w‖ = 1) (mixed : Bool),
    let W := trialPathWeight c d P weight base u w mixed
    |trialSized a b k m (trialContinue i f) (trialContinue j g) W -
      trialSized x y r t f g W| ≤
      ((i.natAbs : ℝ) + j.natAbs) * trialPathCost M H L P η R T mixed := by
  obtain ⟨H,hH⟩ := trial_forward_path M decay
  refine ⟨H,?_⟩
  intro weight v hweight
  obtain ⟨h0,h⟩ := hH weight v hweight
  refine ⟨h0,?_⟩
  intro α β _ _ _ _ a b k m x y r t n₁ n₂ i j hx hy hr ht P η hP hη ha hb f g mask tag
    c hc d hd L R T hL hR hT hR' hT' hcL hdL hf hm hg htg base u w hu hw mixed W
  by_cases hi : 0 ≤ i
  · exact h a b k m x y r t n₁ n₂ i j hi hx hy hr ht P η hP hη ha hb f g mask tag
      c hc d hd L R T hL hR hT hR' hT' hcL hdL hf hm hg htg base u w hu hw mixed
  unfold W
  rw [trial_parts_exchange,trial_parts_exchange x y r t,trial_continue_exchange,
    trial_continue_exchange j]
  have hneg := h k m a b r t x y n₂ n₁ (-i) (-j) (by omega)
    (by omega) (by omega) (by omega) (by omega) P η hP hη hb ha
    (fun V Y => f Y V) (fun V Y => g Y V) (fun V Y => mask Y V) (fun V Y => tag Y V)
    d hd c hc L R T hL hR hT hR' hT' hdL hcL
    (fun V hV Y hY => hf Y hY V hV) (by rw [expect_comm]; exact hm)
    (fun V hV Y hY => hg Y hY V hV) (by rw [expect_comm]; exact htg)
    base u w hu hw mixed
  simpa only [Int.natAbs_neg] using hneg

end Window.Pairs
