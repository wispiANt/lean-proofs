module

public import Joined.FirstStopSampleReplacement

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem expect_map_embedding' {α β : Type*} (e : α ↪ β) (S : Finset α) (f : β → ℝ) :
    (𝔼 x ∈ S.map e, f x) = 𝔼 x ∈ S, f (e x) := by
  unfold Finset.expect
  rw [card_map,sum_map]

/-- Sampling the replacement inside label from the second row is
sampling without replacement from the actual unused-label population.
The loss bound is independent of how that population is labelled. -/
theorem first_stop_unused_population_replacement {n k : ℕ} (P : Row n)
    (hk : 2 ≤ k) (hP : k ≤ P.card)
    (v : Fin n → ℝ) (hv : ∀ x ∈ P, v x ∈ Set.Icc 0 1)
    (d : Row n → ℝ) (hd : ∀ X, d X ∈ Set.Icc 0 1) :
    let A := (𝔼 x ∈ P, v x)
    let A' (X : Row n) := (𝔼 x ∈ X, v x)
    A*(𝔼 X ∈ P.powersetCard k, d X) ≤
      (𝔼 X ∈ P.powersetCard k, A' X*d X)+
        Real.sqrt (A*(𝔼 X ∈ P.powersetCard k, d X))/Real.sqrt (k : ℝ) := by
  intro A A'
  let e := (P.orderEmbOfFin rfl).toEmbedding
  let E := (mapEmbedding e).toEmbedding
  have hP' : (univ : Row P.card).map e = P := map_orderEmbOfFin_univ P rfl
  have hSlice : (slice P.card k).map E = P.powersetCard k := by
    calc
      _ = ((univ : Row P.card).map e).powersetCard k := (powersetCard_map e k univ).symm
      _ = _ := congrArg (fun X : Row n => X.powersetCard k) hP'
  have hA : A = (∑ x : Fin P.card, v (e x))/(P.card : ℝ) := by
    dsimp only [A]
    calc
      _ = 𝔼 x ∈ (univ : Row P.card).map e, v x :=
        congrArg (fun X : Row n => 𝔼 x ∈ X, v x) hP'.symm
      _ = _ := by rw [expect_map_embedding',expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  rw [hA,← hSlice,expect_map_embedding',expect_map_embedding']
  have hA' (X : Row P.card) (hX : X ∈ slice P.card k) :
      A' (E X) = (∑ x ∈ X, v (e x))/(k : ℝ) := by
    change (𝔼 x ∈ X.map e, v x) = _
    rw [expect_map_embedding',expect_eq_sum_div_card,(mem_powersetCard.mp hX).2]
  rw [expect_congr rfl (fun X hx => congrArg (fun a : ℝ => a*d (E X)) (hA' X hx))]
  exact first_stop_uniform_sample_replacement hk hP (fun x => v (e x))
    (fun x => hv _ (P.orderEmbOfFin_mem rfl x)) (fun X => d (E X)) (fun X => hd (E X))

end WindowRanks
