module

public import Joined.TrialLocalDriftBound
public import Joined.TrialRandomBlockFourth

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_random_pair_drift {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X Y : Finset α) (U V : Finset β)
    (hxy : Disjoint X Y) (huv : Disjoint U V)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (L P η : ℝ) (hL : 0 ≤ L) (hP : 1 ≤ P) (hη : 0 < η)
    (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (hX : (η*P)^2 ≤ X.card) (hV : (η*P)^2 ≤ V.card)
    (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (M decay : ℝ)
    (hF : AllowedWeight F v M decay) (z : ℤ) :
    let Q := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
    let R := 8 * (M * (4*L)^2)^4 + 128 * (M*2)^4 * Q / η^4
    (𝔼 p : TrialOrders α β, (trialLocalDrift (trialRankWeight c d P F z)
      (X.map p.1.toEmbedding) (Y.map p.1.toEmbedding)
      (U.map p.2.toEmbedding) (V.map p.2.toEmbedding))^4) ≤ R/P^8 := by
  intro Q R
  have hp : 0 < P := by linarith
  have hx : X.Nonempty := by
    rw [← card_pos]
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (η*P)^2) hX)
  have hv : V.Nonempty := by
    rw [← card_pos]
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (η*P)^2) hV)
  let r (p : TrialOrders α β) := trialLocalDrift (trialRankWeight c d P F z)
    (X.map p.1.toEmbedding) (Y.map p.1.toEmbedding)
    (U.map p.2.toEmbedding) (V.map p.2.toEmbedding)
  let a (p : TrialOrders α β) := 𝔼 x ∈ X.map p.1.toEmbedding, c x
  let b (p : TrialOrders α β) := 𝔼 y ∈ V.map p.2.toEmbedding, d y
  let J := Q*(1/(η*P))^4
  refine le_trans (trial_reverse_drift_fourth univ univ_nonempty r a b
    (M*(4*L/P)^2) (M*(2/P)) J J ?_ ?_ ?_) ?_
  · intro p _
    exact trial_local_drift_bound _ _ _ _ hx.map hv.map
      ((disjoint_map _).mpr hxy) ((disjoint_map _).mpr huv)
      c d L hbc hbd P hP F v M decay hF z
  · rw [← univ_product_univ,expect_product]
    simp only [a,expect_const univ_nonempty]
    exact trial_random_block_fourth X c hc L P η hL hp hη hbc hX
  · rw [← univ_product_univ,expect_product]
    simp only [b,expect_const univ_nonempty]
    exact trial_random_block_fourth V d hd L P η hL hp hη hbd hV
  · unfold R J
    apply le_of_eq
    field_simp
    ring

end Window.Pairs
