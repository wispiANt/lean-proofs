module
public import Multipartite.Graph
@[expose] public section
namespace Gap.Graph
open Finset Relation
variable {k r : ℕ} (G : Graph k r)

theorem exists_min (hr : 2 ≤ r) : ∃ S, G.Covers S ∧ S.card = G.cost := by
  classical
  letI := Fintype.ofFinite G.V
  apply Nat.sInf_mem (s := {n | ∃ S, G.Covers S ∧ S.card = n})
  exact ⟨_, univ, fun y => ⟨(⟨0, by omega⟩, y), mem_univ _, .refl⟩, rfl⟩

theorem cost_le {S} (h : G.Covers S) : G.cost ≤ S.card :=
  Nat.sInf_le (s := {n | ∃ T, G.Covers T ∧ T.card = n}) ⟨S,h,rfl⟩
end Gap.Graph
