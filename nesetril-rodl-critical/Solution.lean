module

public import Bound
public import Connect
@[expose] public section

namespace NR
open Chain

def M (k : ℕ) := limit (k-2) (10 * count (k-2))

theorem examples (k : ℕ) (hk : 5 ≤ k) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      N ≤ Nat.card V ∧ FourConnected G ∧ Critical G k ∧
      ∀ H : G.Subgraph, Critical H.coe (k-1) → Nat.card H.verts ≤ M k := by
  obtain ⟨p,rfl⟩ : ∃ p, k = p+1+1 := ⟨k-2,by omega⟩
  have hp : 3 ≤ p := by omega
  have hr : 0 < N+5 := by omega
  let C := make hp hr
  exact ⟨X p (N+5),inferInstance,C.graph,(show N ≤ N+5 by omega).trans order,
    C.connected (by omega),C.critical,fun H hc => C.bounded H (coverage hp hr) hc⟩

theorem nesetril_rodl : Target := fun k hk => ⟨M k,examples k hk⟩
