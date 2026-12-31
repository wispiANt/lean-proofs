module

public import Model

@[expose] public section

namespace YK3
open Finset
open scoped Classical
noncomputable section

structure Net (k : ℕ) where
  V : Type
  E : Type
  [vertices : Fintype V]
  [arcs : Fintype E]
  [pos : Nonempty V]
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e
  w : E → ℝ
  x : E → ℝ
  hw : ∀ e, 0 < w e
  hx : ∀ e, 0 ≤ x e
  mark : (Fin k → E) → Prop
  simple : ∀ z, mark z → Function.Injective (src ∘ z)
  follows : ∀ z, mark z → ∀ i, dst (z i) = src (z (finRotate k i))
  high : ∀ z, mark z → 1 ≤ ∑ i, x (z i)

attribute [instance] Net.vertices Net.arcs Net.pos

namespace Net
variable {k : ℕ} (G : Net k)

def Expensive (C : ℝ) : Prop :=
  ∀ U : Finset G.E, (∀ z, G.mark z → ∃ i, z i ∈ U) →
    C * (∑ e, G.w e * G.x e) < ∑ e ∈ U, G.w e

end Net
end
end YK3
