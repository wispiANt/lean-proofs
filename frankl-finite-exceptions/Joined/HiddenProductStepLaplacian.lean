module

public import Joined.HiddenExchangeAggregate
public import Joined.HiddenProductStepDrift

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The drift of the actual mixed step is the exchange sum in the
deleted part with the exact deletion-and-reextension normalization. -/
theorem hidden_product_mixed_step_laplacian {n m d e : ℕ}
    (mode : HiddenFieldMode) (U : Row n) (V : Row m)
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop) (U.card ≤ d) (U.card+d ≤ n) mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (V.card+1 ≤ e) (V.card+1+e ≤ m) mode) (he : e ≤ m)
    (g : Row n → Row m → ℝ) :
    let F (X : Row n) (Y : Row m) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, g A B
    (𝔼 x ∈ U, 𝔼 y ∈ Vᶜ, (F (U.erase x) (insert y V)-F U V)) =
      hiddenExchangeSum (fun X => F X V) U /
        (2*(U.card : ℝ)*((Uᶜ.card : ℝ)+1)) := by
  intro F
  let G (A : Row n) := 𝔼 B ∈ hiddenPartRows mode e V, g A B
  have H := hidden_product_mixed_step_drift mode U V hI hO he g
  change _ = hiddenPartDeletionDrift mode d G U at H
  rw [H]
  have hPoint (x : Fin n) (hx : x ∈ U) : (𝔼 y ∈ (U.erase x)ᶜ,
      F (insert y (U.erase x)) V) = F (U.erase x) V := by
    change (𝔼 y ∈ (U.erase x)ᶜ, 𝔼 A ∈ hiddenPartRows mode d (insert y (U.erase x)), G A) = _
    apply hidden_add_label_average mode (U.erase x) _ G
    rw [card_erase_add_one hx]
    exact hI
  have hLap := field_deletion_laplacian (fun X => F X V) U
  rw [expect_congr rfl (fun x hx => by rw [hPoint x hx]),← sum_neg_distrib] at hLap
  simp only [neg_sub] at hLap
  change (𝔼 x ∈ U, ((𝔼 y ∈ (U.erase x)ᶜ, F (insert y (U.erase x)) V)-F U V)) = _
  rw [expect_congr rfl (fun x hx => by rw [hPoint x hx])]
  exact hLap

end WindowRanks
