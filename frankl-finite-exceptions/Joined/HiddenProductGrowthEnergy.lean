module

public import Joined.HiddenLevelDecomposition
public import Joined.HiddenTerminalGrowthEnergy

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Increasing the first observation in a product hidden field has
the same terminal energy bound as a one-part field. Averaging over
the other part contracts its squared hidden input. -/
theorem hidden_product_growth_inside {n m d e k l N : ℕ} (mode : HiddenFieldMode)
    (hd : d ≤ n) (hN : k+N ≤ n) (hl : l ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (hRoom : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+N ≤ d) (k+N+d ≤ n) mode)
    (hOther : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ e) (l+e ≤ m) mode)
    (hMargin : ∀ i < N, HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+i+2 ≤ d ∧ δ ≤ ((d-(k+i) : ℕ) : ℝ))
      (k+i+d+2 ≤ n ∧ δ ≤ ((n-(k+i)-d : ℕ) : ℝ)) mode)
    (g : Row n → Row m → ℝ) :
    let F (X : Row n) (Y : Row m) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, g A B
    (𝔼 q : Equiv.Perm (Fin m), 𝔼 p : Equiv.Perm (Fin n),
      (F (orderedPrefix p (k+N)) (orderedPrefix q l)-F (orderedPrefix p k) (orderedPrefix q l))^2) ≤
      (N : ℝ)*((𝔼 A ∈ slice n d, 𝔼 B ∈ slice m e, (g A B)^2)/δ) := by
  intro F
  let G (Y : Row m) (A : Row n) := 𝔼 B ∈ hiddenPartRows mode e Y, g A B
  have hP (q : Equiv.Perm (Fin m)) :
      (𝔼 p : Equiv.Perm (Fin n),
        (F (orderedPrefix p (k+N)) (orderedPrefix q l)-F (orderedPrefix p k) (orderedPrefix q l))^2) ≤
        (N : ℝ)*((𝔼 A ∈ slice n d, (G (orderedPrefix q l) A)^2)/δ) :=
    hidden_terminal_growth_energy mode hd hN δ hδ hRoom hMargin (G (orderedPrefix q l))
  refine (expect_le_expect (fun q _ => hP q)).trans ?_
  rw [← mul_expect,← expect_div,uniform_order_prefix hl
    (fun Y => 𝔼 A ∈ slice n d, (G Y A)^2),expect_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ hδ.le
  apply expect_le_expect
  intro A _
  refine (expect_le_expect (fun Y _ => hidden_part_expect_square_le mode Y (g A))).trans_eq ?_
  exact hidden_part_uniform_marginal mode hOther _

end WindowRanks
