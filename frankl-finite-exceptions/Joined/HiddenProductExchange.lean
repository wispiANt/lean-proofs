module

public import Joined.HiddenExchangeAggregate

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The two-part exchange increment at a smaller observation is the
conditional mean of the terminal exchange increment. -/
theorem hidden_product_exchange_increment_tower {n m k l k' l' d e : ℕ}
    (mode : HiddenFieldMode) (hk : k ≤ l) (hk' : k' ≤ l')
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop) (l ≤ d) (l+d ≤ n) mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop) (l' ≤ e) (l'+e ≤ m) mode)
    (U : Row n) (V : Row m) (hU : U.card = k) (hV : V.card = k')
    (σ : Equiv.Perm (Fin n)) (g : Row n → Row m → ℝ) :
    let F (X : Row n) (Y : Row m) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, g A B
    F (U.map σ.toEmbedding) V-F U V =
      𝔼 X ∈ hiddenPartRows .contains l U, 𝔼 Y ∈ hiddenPartRows .contains l' V,
        (F (X.map σ.toEmbedding) Y-F X Y) := by
  intro F
  let G (A : Row n) := 𝔼 B ∈ hiddenPartRows mode e V, g A B
  have hLeft := hidden_part_exchange_increment_tower mode hk hI U hU σ G
  change F (U.map σ.toEmbedding) V-F U V =
    𝔼 X ∈ hiddenPartRows .contains l U, (F (X.map σ.toEmbedding) V-F X V) at hLeft
  rw [hLeft]
  apply expect_congr rfl
  intro X _
  have H (Z : Row n) : F Z V = 𝔼 Y ∈ hiddenPartRows .contains l' V, F Z Y := by
    dsimp only [F]
    rw [expect_comm (hiddenPartRows .contains l' V) (hiddenPartRows mode d Z)]
    exact expect_congr rfl (fun A _ => (hidden_part_terminal_mean mode hk' hO V hV (g A)).symm)
  rw [H (X.map σ.toEmbedding),H X,expect_sub_distrib]

private theorem finite_expect_square_le {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty)
    (F : Ω → ℝ) : (𝔼 x ∈ S, F x)^2 ≤ 𝔼 x ∈ S, (F x)^2 := by
  simpa only [mul_one,one_pow,expect_const hS] using expect_mul_sq_le_sq_mul_sq S F (fun _ => 1)

/-- For a product hidden field, the exchange sum in the changed part
commutes with the terminal conditional mean. Its squared exchange sum
is dominated by the terminal conditional mean. -/
theorem hidden_product_exchange_aggregate_tower {n m k l k' l' d e : ℕ}
    (mode : HiddenFieldMode) (hk : k ≤ l) (hk' : k' ≤ l')
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop) (l ≤ d) (l+d ≤ n) mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop) (l' ≤ e) (l'+e ≤ m) mode)
    (U : Row n) (V : Row m) (hU : U.card = k) (hV : V.card = k')
    (hU' : (hiddenPartRows .contains l U).Nonempty)
    (hV' : (hiddenPartRows .contains l' V).Nonempty)
    (g : Row n → Row m → ℝ) :
    let F (Y : Row m) (X : Row n) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, g A B
    hiddenExchangeSum (F V) U =
      (𝔼 X ∈ hiddenPartRows .contains l U, 𝔼 Y ∈ hiddenPartRows .contains l' V,
        hiddenExchangeSum (F Y) X) ∧
    hiddenExchangeSquares (F V) U ≤
      𝔼 X ∈ hiddenPartRows .contains l U, 𝔼 Y ∈ hiddenPartRows .contains l' V,
        hiddenExchangeSquares (F Y) X := by
  intro F
  constructor
  · simp only [hiddenExchangeSum,expect_sum_comm]
    exact sum_congr rfl (fun p _ =>
      hidden_product_exchange_increment_tower mode hk hk' hI hO U V hU hV (Equiv.swap p.val.1 p.val.2) g)
  · simp only [hiddenExchangeSquares,expect_sum_comm]
    apply sum_le_sum
    intro p _
    let σ := Equiv.swap p.val.1 p.val.2
    let D (X : Row n) (Y : Row m) := F Y (X.map σ.toEmbedding)-F Y X
    have H : D U V = 𝔼 X ∈ hiddenPartRows .contains l U, 𝔼 Y ∈ hiddenPartRows .contains l' V,
        D X Y := hidden_product_exchange_increment_tower mode hk hk' hI hO U V hU hV σ g
    change (D U V)^2 ≤ _
    rw [H]
    refine (finite_expect_square_le _ hU' _).trans (expect_le_expect (fun X _ => ?_))
    exact finite_expect_square_le _ hV' _

end WindowRanks
