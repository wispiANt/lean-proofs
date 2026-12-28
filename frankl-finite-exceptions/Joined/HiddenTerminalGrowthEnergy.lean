module

public import Joined.ConditionalVarianceTelescope
public import Joined.HiddenAdditionEnergy

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The finite L² difference from the center to a larger observation
is bounded by the number of revealed labels times the one-label
energy at the common unobserved margin. -/
theorem hidden_terminal_growth_energy {n d k N : ℕ} (mode : HiddenFieldMode)
    (hd : d ≤ n) (hN : k+N ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (hRoom : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+N ≤ d) (k+N+d ≤ n) mode)
    (hMargin : ∀ i < N, HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+i+2 ≤ d ∧ δ ≤ ((d-(k+i) : ℕ) : ℝ))
      (k+i+d+2 ≤ n ∧ δ ≤ ((n-(k+i)-d : ℕ) : ℝ)) mode)
    (g : Row n → ℝ) :
    let F (X : Row n) := 𝔼 A ∈ hiddenPartRows mode d X, g A
    (𝔼 p : Equiv.Perm (Fin n), (F (orderedPrefix p (k+N))-F (orderedPrefix p k))^2) ≤
      (N : ℝ)*((𝔼 A ∈ slice n d, (g A)^2)/δ) := by
  intro F
  let W (_ : Equiv.Perm (Fin n)) := (1 : ℝ)
  let G (i : ℕ) (p : Equiv.Perm (Fin n)) := F (orderedPrefix p (k+i))
  let h i := finiteOrderHistory (n := n) (k+i)
  let V := 𝔼 A ∈ slice n d, (g A)^2
  have hV : 0 ≤ V := expect_nonneg fun _ _ => sq_nonneg _
  have hTerm (p : Equiv.Perm (Fin n)) : G 0 p = finiteHistoryAverage W (G N) (h 0) p :=
    (hidden_part_order_history_mean mode (by omega : k+0 ≤ k+N) hN hRoom g p).symm
  have hStep (i : ℕ) (hi : i < N) (p : Equiv.Perm (Fin n)) :
      G i p = finiteHistoryAverage W (G (i+1)) (h i) p := by
    have hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
        (k+(i+1) ≤ d) (k+(i+1)+d ≤ n) mode := by
      cases mode <;> simp only [HiddenFieldMode.rec] at hRoom ⊢ <;> omega
    exact (hidden_part_order_history_mean mode (by omega : k+i ≤ k+(i+1))
      (by omega : k+(i+1) ≤ n) hFit g p).symm
  have H := finite_conditional_variance_telescope N W (fun _ => zero_le_one) G h hTerm hStep
  simp only [W,one_mul] at H
  have hTel : (𝔼 p : Equiv.Perm (Fin n), (G N p-G 0 p)^2) =
      ∑ i ∈ range N, 𝔼 p : Equiv.Perm (Fin n), (G (i+1) p-G i p)^2 := by
    simp only [expect_eq_sum_div_card,H,sum_div]
  change (𝔼 p : Equiv.Perm (Fin n), (G N p-G 0 p)^2) ≤ (N : ℝ)*(V/δ)
  rw [hTel,show (N : ℝ)*(V/δ) = ∑ _ ∈ range N, V/δ by simp]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  let D : ℝ := HiddenFieldMode.rec (motive := fun _ => ℝ)
      ((d-(k+i) : ℕ) : ℝ) ((n-(k+i)-d : ℕ) : ℝ) mode
  have hR : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+i+2 ≤ d) (k+i+d+2 ≤ n) mode := by
    cases mode <;> exact (hMargin i hi').1
  have hD : δ ≤ D := by cases mode <;> exact (hMargin i hi').2
  have hE := hidden_addition_energy mode hd (show k+i < n by omega) hR g
  change (𝔼 p : Equiv.Perm (Fin n),
    (F (orderedPrefix p (k+i+1))-F (orderedPrefix p (k+i)))^2) ≤ V/D at hE
  simp only [G,← Nat.add_assoc]
  exact hE.trans (div_le_div_of_nonneg_left hV hδ hD)

end WindowRanks
