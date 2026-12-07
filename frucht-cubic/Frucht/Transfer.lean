module

public import Mathlib

@[expose] public section

namespace Frucht

open scoped Classical

variable {V : Type*} {n : ℕ} (H : SimpleGraph V) (e : V ≃ Fin n)

/-- Relabeling a graph by `e` preserves connectivity in both directions. -/
theorem finTransfer_connected : (H.map e).Connected ↔ H.Connected := by
  let i := SimpleGraph.Iso.map e H
  exact ⟨SimpleGraph.Connected.map i.symm.toHom i.symm.surjective,
    SimpleGraph.Connected.map i.toHom i.surjective⟩

/-- The degree at a new label is the number of neighbors at the original vertex. -/
theorem finTransfer_degree (v : V) : (H.map e).degree (e v) = Nat.card (H.neighborSet v) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((SimpleGraph.Iso.map e H).mapNeighborSet v).symm

/-- Conjugation by the relabeling identifies the automorphism groups, in the public direction. -/
def finTransfer_autMulEquiv : ((H.map e) ≃g (H.map e)) ≃* (H ≃g H) where
  toEquiv := RelIso.relIsoCongr (SimpleGraph.Iso.map e H).symm (SimpleGraph.Iso.map e H).symm
  map_mul' a b := by
    apply RelIso.ext
    intro v
    simp [RelIso.relIsoCongr, RelIso.mul_apply]

#print axioms finTransfer_connected
#print axioms finTransfer_degree
#print axioms finTransfer_autMulEquiv

end Frucht
