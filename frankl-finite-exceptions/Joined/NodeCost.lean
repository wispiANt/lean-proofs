module

public import Joined.LastTools.Slice
public import Joined.NodeBottomCost
public import Joined.NodePoolCost

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodePoolMean {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (F : Row n) (K g b : ℕ) (i : ℤ) (f : Row n → ℝ) :=
  LastTools.smean (univ : Row m) ((((b*K:ℕ):ℤ)+(b:ℤ)*i).toNat) fun X =>
    LastTools.smean (univ : Row N) ((((b*g-F.card:ℕ):ℤ)-(b:ℤ)*i).toNat) fun Y =>
      f ((X.map σ ∪ Y.map τ) ∪ F)

noncomputable def nodeBottomIndicator {n : ℕ} (c : Fin n → ℝ) (q b L : ℕ) (X : Row n) : ℝ :=
  @ite ℝ (q ≤ b ∧ (∑ x ∈ X, c x) < -(b:ℝ)*L/(↑(2:ℕ):ℝ)) (Classical.propDecidable _) 1 0

noncomputable def nodeCost {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I F : Row n)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n) (b : ℕ) :=
  (↑(2:ℕ):ℝ)*M*nodePoolMean σ τ F K g b (-(L:ℤ)) (nodeBottomIndicator c q b L) +
    ∑ i ∈ Ioc (-(L:ℤ)) L, nodePoolMean σ τ F K g b i
      (nodePoolIndicator I c K g L M q J h₀ δ ε P D b i)

theorem node_cost_below {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I F : Row n)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n) (b : ℕ) (hb : b < q) :
    nodeCost σ τ I F c K g L M q J h₀ δ ε P D b = 0 := by
  simp [nodeCost,nodePoolMean,LastTools.smean,nodeBottomIndicator,nodePoolIndicator,
    nodePoolEvent,not_le.mpr hb,expect_eq_sum_div_card]

end Window.Pairs
