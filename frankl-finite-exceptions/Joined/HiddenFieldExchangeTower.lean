module

public import Joined.HiddenFieldEquivariance
public import Joined.HiddenPartTower

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem hidden_part_terminal_mean {n k l d : ℕ} (mode : HiddenFieldMode)
    (hkl : k ≤ l) (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ d) (l+d ≤ n) mode) (X : Row n) (hX : X.card = k) (g : Row n → ℝ) :
    (𝔼 A ∈ hiddenPartRows .contains l X, 𝔼 Y ∈ hiddenPartRows mode d A, g Y) =
      𝔼 Y ∈ hiddenPartRows mode d X, g Y := by
  have h (Z : Row n) : hiddenPartRows .contains l Z = (slice n l).filter (Z ⊆ ·) := by
    ext Y
    simp only [hiddenPartRows,mem_filter]
  rw [h]
  cases mode
  · exact hidden_part_containing_tower X hX hkl hFit g
  · exact hidden_part_avoiding_tower X hX hkl hFit g

/-- A transposition increment at the current observed size is the
conditional mean of the terminal increment. The same statement holds
for arbitrary ground-set permutations. -/
theorem hidden_part_exchange_increment_tower {n k l d : ℕ} (mode : HiddenFieldMode)
    (hkl : k ≤ l) (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ d) (l+d ≤ n) mode) (X : Row n) (hX : X.card = k)
    (e : Equiv.Perm (Fin n)) (g : Row n → ℝ) :
    let F Y := 𝔼 A ∈ hiddenPartRows mode d Y, g A
    F (X.map e.toEmbedding)-F X =
      𝔼 A ∈ hiddenPartRows .contains l X, (F (A.map e.toEmbedding)-F A) := by
  intro F
  have hA := hidden_part_terminal_mean mode hkl hFit X hX g
  have hB := hidden_part_terminal_mean mode hkl hFit (X.map e.toEmbedding) ((card_map _).trans hX) g
  change (𝔼 A ∈ hiddenPartRows .contains l X, F A) = F X at hA
  change (𝔼 A ∈ hiddenPartRows .contains l (X.map e.toEmbedding), F A) =
    F (X.map e.toEmbedding) at hB
  rw [← hB,← hA,hidden_part_relabel_mean,← expect_sub_distrib]

/-- The squared exchange increment at the current observed size is
bounded by the average terminal squared exchange increment. -/
theorem hidden_part_exchange_gamma_tower {n k l d : ℕ} (mode : HiddenFieldMode)
    (hkl : k ≤ l) (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ d) (l+d ≤ n) mode) (X : Row n) (hX : X.card = k)
    (h : (hiddenPartRows .contains l X).Nonempty)
    (e : Equiv.Perm (Fin n)) (g : Row n → ℝ) :
    let F Y := 𝔼 A ∈ hiddenPartRows mode d Y, g A
    (F (X.map e.toEmbedding)-F X)^2 ≤
      𝔼 A ∈ hiddenPartRows .contains l X, (F (A.map e.toEmbedding)-F A)^2 := by
  intro F
  have H := hidden_part_exchange_increment_tower mode hkl hFit X hX e g
  change F (X.map e.toEmbedding)-F X = _ at H
  rw [H]
  have H' := expect_mul_sq_le_sq_mul_sq (hiddenPartRows .contains l X)
    (fun A => F (A.map e.toEmbedding)-F A) (fun _ => 1)
  simpa only [mul_one,one_pow,expect_const h] using H'

end WindowRanks
