module

public import Joined.HiddenTerminalExchange
public import Joined.MatchingAverageNoise
public import Joined.MergerOverlapAverage

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Relabelled matching noise is controlled directly by the product
of the residual norm and its ordered exchange-sum norm. -/
theorem slice_matching_dirichlet {n k : ℕ}
    (g : Row n → ℝ) (edges : List (DistinctLabelPair n)) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hInv : ∀ x y : Fin n, x ≠ y → Function.Involutive
      (relabelSlice (n := n) (k := k) (Equiv.swap x y)))
    (hComm : ∀ π : Equiv.Perm (Fin n),
      (edges.map (fun e => relabelSlice (n := n) (k := k)
        (Equiv.swap (π e.val.1) (π e.val.2)))).Pairwise
          (fun τ ω => ∀ x, τ (ω x) = ω (τ x))) :
    (𝔼 π : Equiv.Perm (Fin n), 𝔼 X : SlicePoint n k, matchingNoiseSquaredChange p
      (edges.map (fun e => relabelSlice (n := n) (k := k)
        (Equiv.swap (π e.val.1) (π e.val.2)))) (fun x => g x.val) X) ≤
      (2*p*(edges.length : ℝ)/(Fintype.card (DistinctLabelPair n) : ℝ))*
        Real.sqrt (𝔼 X : SlicePoint n k, (g X.val)^2)*
          Real.sqrt (𝔼 X : SlicePoint n k, (hiddenExchangeSum g X.val)^2) := by
  classical
  let G (X : SlicePoint n k) := g X.val
  let D (X : SlicePoint n k) := hiddenExchangeSum g X.val
  let σ (x y : Fin n) := relabelSlice (n := n) (k := k) (Equiv.swap x y)
  let A := (Fintype.card (SlicePoint n k) : ℝ)
  let B := (Fintype.card (DistinctLabelPair n) : ℝ)
  have hEnergy (e : DistinctLabelPair n) :
      (∑ X : SlicePoint n k, (G X-G (σ e.val.1 e.val.2 X))^2) =
      2*(∑ X : SlicePoint n k, G X*(G X-G (σ e.val.1 e.val.2 X))) := by
    have H := exchange_square_sum (σ e.val.1 e.val.2) (hInv e.val.1 e.val.2 e.property) G
    unfold exchangeDiff at H
    calc
      _ = ∑ X : SlicePoint n k, (G (σ e.val.1 e.val.2 X)-G X)^2 :=
        sum_congr rfl (fun _ _ => by ring)
      _ = _ := H.trans (by
        rw [← mul_neg,← sum_neg_distrib]
        exact congrArg (fun s : ℝ => 2*s) (sum_congr rfl (fun _ _ => by ring)))
  have hSum :
      (∑ e : DistinctLabelPair n, ∑ X : SlicePoint n k, (G X-G (σ e.val.1 e.val.2 X))^2) =
        2*(∑ X : SlicePoint n k, G X*(-D X)) := by
    simp only [hEnergy,← mul_sum]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro X _
    rw [← mul_sum]
    congr 1
    unfold D hiddenExchangeSum
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun e _ => by
      change g X.val-g (X.val.map (Equiv.swap e.val.1 e.val.2).toEmbedding) = _
      ring)
  have H := matching_average_noise_energy edges σ p hp G hInv hComm
  have hL : (𝔼 X : SlicePoint n k, G X*(-D X)) ≤
      Real.sqrt (𝔼 X : SlicePoint n k, (G X)^2)*
        Real.sqrt (𝔼 X : SlicePoint n k, (D X)^2) := by
    refine (le_abs_self _).trans ?_
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt,Real.sq_sqrt]
    · simpa only [neg_sq] using
        expect_mul_sq_le_sq_mul_sq (univ : Finset (SlicePoint n k)) G (fun X => -D X)
    all_goals exact expect_nonneg fun _ _ => sq_nonneg _
  have hScale : 0 ≤ 2*p*(edges.length : ℝ)/B := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.1) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  calc
    _ ≤ (p*(edges.length : ℝ)*(𝔼 e : DistinctLabelPair n,
        ∑ X : SlicePoint n k, (G X-G (σ e.val.1 e.val.2 X))^2))/A := by
      have H' := div_le_div_of_nonneg_right H (show 0 ≤ A from Nat.cast_nonneg _)
      simpa only [expect_eq_sum_div_card,card_univ,← sum_div,div_div,A,σ,G,mul_comm (a := (Fintype.card (SlicePoint n k) : ℝ))] using H'
    _ = (2*p*(edges.length : ℝ)/B)*(𝔼 X : SlicePoint n k, G X*(-D X)) := by
      rw [expect_eq_sum_div_card,card_univ,hSum,expect_eq_sum_div_card,card_univ]
      change (p*(edges.length : ℝ)*(2*(∑ X : SlicePoint n k, G X*(-D X))/B))/A = _
      ring
    _ ≤ _ := by
      change _ ≤ (2*p*(edges.length : ℝ)/B)*
        Real.sqrt (𝔼 X : SlicePoint n k, (G X)^2)*Real.sqrt (𝔼 X : SlicePoint n k, (D X)^2)
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left hL hScale
        _ = _ := by ring

end WindowRanks
