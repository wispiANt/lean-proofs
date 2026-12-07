module

public import Frucht

public section

universe u
noncomputable section
open scoped Classical

theorem frucht_cubic (G : Type u) [Group G] [Finite G] :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.Connected ∧ (∀ v, H.degree v = 3) ∧ Nonempty ((H ≃g H) ≃* G) := by
  have hp : 0 < Nat.card G := Nat.card_pos
  by_cases h1 : Nat.card G = 1
  · refine ⟨12, Frucht.witness12, Frucht.witness12_connected, ?_,
      ⟨Frucht.witness12_aut_mulEquiv h1⟩⟩
    intro v
    convert Frucht.witness12_degree v using 2
  by_cases h2 : Nat.card G = 2
  · refine ⟨10, Frucht.witness10, Frucht.witness10_connected, ?_,
      ⟨Frucht.witness10_aut_mulEquiv G h2⟩⟩
    intro v
    convert Frucht.witness10_degree v using 2
  exact Frucht.cayleyBuild_fin (by omega)
