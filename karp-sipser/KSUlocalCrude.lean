module
public import KSUlocalNear
public import KSUrectSplit
@[expose] public section
noncomputable section
namespace ULocal
open KS KSRandom Finset KSAttachment Filter Topology
variable {V : Type} [Fintype V] [LinearOrder V]

open scoped Classical in
def inside (W : Finset V) (E : V → V → Prop) :=
  (W ×ˢ W).filter fun e => e.1 < e.2 ∧ E e.1 e.2

open scoped Classical in
def crude (W : Finset V) (U : Finset V) (N : Slots W W → Finset (Slots W W))
    (s : Finset (Slots W W)) :=
  s.filter fun x => x.1.val ∈ U ∨ ∃ y ∈ s, y ≠ x ∧ y ∈ N x

def tame (δ η : ℝ) (W : Finset V) (E : V → V → Prop) :=
  ((inside W E).card : ℝ) ≤ (1+δ)*W.card ∧
    ∀ H ⊆ W, (H.card : ℝ) ≤ η*W.card →
      (((inside W E).filter (fun e => e.1 ∈ H ∨ e.2 ∈ H)).card : ℝ) ≤ δ*W.card

end ULocal
end
