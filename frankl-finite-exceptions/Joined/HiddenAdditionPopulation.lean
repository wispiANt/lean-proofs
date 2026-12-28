module

public import Joined.HiddenFieldAdditionMoment
public import Joined.HiddenPartTower

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem mapped_expectation {α β : Type*} (p : α ↪ β) (S : Finset α) (F : β → ℝ) :
    (𝔼 x ∈ S.map p, F x) = 𝔼 x ∈ S, F (p x) := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]

open Classical in
/-- The addition variance bound applies to a hidden slice on any
unused-label population, with either conditioning mode. -/
theorem hidden_addition_population_variance {n d : ℕ} (P : Row n) (mode : HiddenFieldMode)
    (hd : d ≤ P.card)
    (hk : HiddenFieldMode.rec (motive := fun _ => Prop) (2 ≤ d) (2 ≤ P.card-d) mode)
    (g : Row n → ℝ) :
    let T := P.powersetCard d
    let μ := 𝔼 A ∈ T, g A
    let step := HiddenFieldMode.rec (motive := fun _ => Fin n → Row n → Prop)
      (fun x A => x ∈ A) (fun x A => x ∉ A) mode
    let den : ℝ := HiddenFieldMode.rec (motive := fun _ => ℝ) (d : ℝ) ((P.card-d : ℕ) : ℝ) mode
    (𝔼 x ∈ P, ((𝔼 A ∈ T.filter (step x), g A)-μ)^2) ≤
      (𝔼 A ∈ T, (g A-μ)^2)/den := by
  classical
  intro T μ step den
  let p := (P.orderEmbOfFin rfl).toEmbedding
  let E := (mapEmbedding p).toEmbedding
  let S := slice P.card d
  let F (A : Row P.card) := g (E A)
  let B := 𝔼 A ∈ S, F A
  have hP : (univ : Row P.card).map p = P := map_orderEmbOfFin_univ P rfl
  have hT : S.map E = T := by
    change ((univ : Row P.card).powersetCard d).map E = P.powersetCard d
    rw [← powersetCard_map p d univ,hP]
  have hB : μ = B := calc
    _ = 𝔼 A ∈ S.map E, g A := congrArg (fun T => 𝔼 A ∈ T, g A) hT.symm
    _ = _ := mapped_expectation E S g
  have hF : ∀ x : Fin P.card,
      (𝔼 A ∈ T.filter (step (p x)), g A) =
      𝔼 A ∈ S.filter (fun A => step (p x) (E A)), F A := by
    intro x
    have H : (S.filter (fun A => step (p x) (E A))).map E = T.filter (step (p x)) := by
      rw [← hT,filter_map]
      rfl
    rw [← H,mapped_expectation]
  rw [hB]
  have hRight : (𝔼 A ∈ T, (g A-B)^2) = 𝔼 A ∈ S, (F A-B)^2 := by
    rw [← hT,mapped_expectation]
  have hLeft : (𝔼 x ∈ P, ((𝔼 A ∈ T.filter (step x), g A)-B)^2) =
      𝔼 x : Fin P.card, ((𝔼 A ∈ T.filter (step (p x)), g A)-B)^2 := by
    calc
      _ = 𝔼 x ∈ (univ : Row P.card).map p, ((𝔼 A ∈ T.filter (step x), g A)-B)^2 :=
        congrArg (fun P => 𝔼 x ∈ P, ((𝔼 A ∈ T.filter (step x), g A)-B)^2) hP.symm
      _ = _ := mapped_expectation p univ _
  rw [hLeft,hRight]
  simp only [hF]
  have hQ (x : Fin P.card) (A : Row P.card) : p x ∈ E A ↔ x ∈ A := mem_map' _
  cases mode
  · simpa only [hF,step,den,HiddenFieldMode.rec,hQ] using
      slice_containing_addition_second_moment hk hd F
  · simpa only [hF,step,den,HiddenFieldMode.rec,hQ] using
      slice_avoiding_addition_second_moment hk hd F

end WindowRanks
