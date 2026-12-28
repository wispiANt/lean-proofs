module

public import Joined.ModifiedRows
public import Joined.NodeRepair
public import Joined.Tree.ClippedPartition

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def nodePass {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L M q J : ℕ)
    (h₀ δ ε P : ℝ) (D : Family n) (b : ℕ) (X : Row n) : Prop :=
  (X ∩ I).card ≤ b*(K-M) ∨
    if b < q then clippedPartition (modifiedRows I c K h₀ δ ε P D) I b (K+g) (K-M) (K+L) X
    else b*δ*P ≤ nodeResidual I c K b h₀ X ∨ nodeRepair I c K g L h₀ ε P D b (J*b/q) X

def nodeOrder {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n) : ArtificialOrder m N n :=
  ⟨σ,τ,nodePass I c K g L M q J h₀ δ ε P D,K,g,L,M⟩

theorem node_order_valid {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hc : NodeScore I c) (hD : Shifted D) :
    (nodeOrder σ τ I c K g L M q J h₀ δ ε P D).Valid := by
  intro b X x y hx hy hxy _
  obtain ⟨_,hi,hr⟩ := node_shift I c K b h₀ hc X x y hx hy hxy
  have hcross : y ∈ I → x ∈ I := fun h => by
    by_contra he
    exact lt_asymm hxy (hc.1 y h x he)
  change nodePass I c K g L M q J h₀ δ ε P D b X →
    nodePass I c K g L M q J h₀ δ ε P D b (rightShift X x y)
  unfold nodePass
  intro hp
  by_cases hbot : (X ∩ I).card ≤ b*(K-M)
  · exact Or.inl (hi.trans hbot)
  right
  replace hp := hp.resolve_left hbot
  split_ifs at hp ⊢ with hb
  · exact clippedPartition_shift (modified_rows_shifted I c K h₀ δ ε P D hc hD)
      hp hx hy hxy hcross hc.1 (fun _ _ => lt_of_not_ge hbot)
  · exact hp.imp (fun h => h.trans hr)
      (node_repair_shift I c K g L h₀ ε P D b _ X x y hc hD hx hy hxy)

end Window.Pairs
