module

public import Joined.FiniteHistoryLinearity
public import Joined.HiddenFieldEquivariance
public import Joined.HiddenProductHistory

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Relabelling both observed parts is equivalent to evaluating the
same conditional field on the relabelled hidden tests. -/
theorem hidden_product_relabel_value {n m d e : ℕ} (mode : HiddenFieldMode)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (X : Row n) (Y : Row m)
    (g : Row n → Row m → ℝ) :
    (𝔼 A ∈ hiddenPartRows mode d (X.map σ.toEmbedding),
      𝔼 B ∈ hiddenPartRows mode e (Y.map τ.toEmbedding), g A B) =
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y,
        g (A.map σ.toEmbedding) (B.map τ.toEmbedding) := by
  rw [hidden_part_relabel_mean mode d X σ (fun A =>
    𝔼 B ∈ hiddenPartRows mode e (Y.map τ.toEmbedding), g A B)]
  exact expect_congr rfl fun A _ =>
    hidden_part_relabel_mean mode e Y τ (g (A.map σ.toEmbedding))

private theorem finite_history_expect_exchange {Ω H Y : Type*} [Fintype Ω]
    (w : Ω → ℝ) (h : Ω → H) (x : Ω) (S : Finset Y) (f : Ω → Y → ℝ) :
    finiteHistoryAverage w (fun z => 𝔼 y ∈ S, f z y) h x =
      𝔼 y ∈ S, finiteHistoryAverage w (fun z => f z y) h x := by
  classical
  unfold finiteHistoryAverage
  dsimp only
  simp only [expect_eq_sum_div_card,← mul_div_assoc,mul_sum,← sum_div,div_div]
  rw [sum_comm,← mul_sum,mul_comm ((S.card : ℝ))]

/-- The conditional change from a fixed relabelling is the
conditional mean of the terminal change over the two ordered
prefix histories. -/
theorem hidden_product_relabel_history_change {n m k l k' l' d e : ℕ}
    (mode : HiddenFieldMode) (hkl : k ≤ l) (hkl' : k' ≤ l') (hl : l ≤ n) (hl' : l' ≤ m)
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop) (l ≤ d) (l+d ≤ n) mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop) (l' ≤ e) (l'+e ≤ m) mode)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) (g : Row n → Row m → ℝ) :
    let F (X : Row n) (Y : Row m) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, g A B
    let D (X : Row n) (Y : Row m) := F (X.map σ.toEmbedding) (Y.map τ.toEmbedding)-F X Y
    finiteHistoryAverage (fun _ => 1) (fun p' =>
      finiteHistoryAverage (fun _ => 1)
        (fun q' => D (orderedPrefix p' l) (orderedPrefix q' l')) (finiteOrderHistory k') q)
      (finiteOrderHistory k) p = D (orderedPrefix p k) (orderedPrefix q k') := by
  intro F D
  let G (A : Row n) (B : Row m) := g (A.map σ.toEmbedding) (B.map τ.toEmbedding)-g A B
  have hD (X : Row n) (Y : Row m) :
      D X Y = 𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, G A B := by
    unfold D
    rw [show F (X.map σ.toEmbedding) (Y.map τ.toEmbedding) =
        𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y,
          g (A.map σ.toEmbedding) (B.map τ.toEmbedding)
      from hidden_product_relabel_value mode σ τ X Y g]
    simp only [F,G,expect_sub_distrib]
  simp only [hD]
  have hOutside (p' : Equiv.Perm (Fin n)) :
      finiteHistoryAverage (fun _ => 1) (fun q' =>
        𝔼 A ∈ hiddenPartRows mode d (orderedPrefix p' l),
        𝔼 B ∈ hiddenPartRows mode e (orderedPrefix q' l'), G A B) (finiteOrderHistory k') q =
      𝔼 A ∈ hiddenPartRows mode d (orderedPrefix p' l),
        𝔼 B ∈ hiddenPartRows mode e (orderedPrefix q k'), G A B := by
    rw [finite_history_expect_exchange]
    exact expect_congr rfl fun A _ => hidden_part_order_history_mean mode hkl' hl' hO (G A) q
  simp only [hOutside]
  exact hidden_part_order_history_mean mode hkl hl hI (fun A =>
    𝔼 B ∈ hiddenPartRows mode e (orderedPrefix q k'), G A B) p

end WindowRanks
