module

public import ShanLinear.Defs

@[expose] public section

namespace ShanLinear
open Finset
variable {P V : Type} [Fintype P] [Fintype V] [DecidableEq V]

/-- A block name is a vertex. The edge indexed by a point consists of all
names whose blocks contain it. -/
def dualEdge (B : V → Finset P) [DecidableEq P] (x : P) : Finset V :=
  univ.filter fun v => x ∈ B v

def Covers (B : V → Finset P) (T : Finset V) : Prop :=
  ∀ x, ∃ v ∈ T, x ∈ B v

variable [DecidableEq P] (B : V → Finset P)

theorem dual_transversal (T : Finset V) :
    Transversal (univ.image (dualEdge B)) T ↔ Covers B T := by
  constructor
  · intro h x
    obtain ⟨v, hv, hx⟩ := h _ (mem_image_of_mem (dualEdge B) (mem_univ x))
    exact ⟨v, hv, (mem_filter.mp hx).2⟩
  · intro h e he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    obtain ⟨v, hv, hx⟩ := h x
    exact ⟨v, hv, mem_filter.mpr ⟨mem_univ _, hx⟩⟩

omit [Fintype P] in
theorem dual_intersection (pair : ∀ x y : P, x ≠ y → ∃! v, x ∈ B v ∧ y ∈ B v)
    (x y : P) (h : x ≠ y) : (dualEdge B x ∩ dualEdge B y).card = 1 := by
  obtain ⟨v, hv, hu⟩ := pair x y h
  refine card_eq_one.mpr ⟨v, ?_⟩
  ext w
  simp only [dualEdge, mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨hu w, fun e => e.symm ▸ hv⟩

/-- A common pair determines a block. Replication greater than one then
prevents duplicates in the image, so the dual is a simple hypergraph. -/
theorem dual_simple {r : ℕ} (hr : 1 < r)
    (rep : ∀ x, (dualEdge B x).card = r)
    (pair : ∀ x y : P, x ≠ y → ∃! v, x ∈ B v ∧ y ∈ B v) :
    (univ.image (dualEdge B)).card = Fintype.card P ∧
    LinearIntersecting (univ.image (dualEdge B)) := by
  constructor
  · refine (card_image_of_injective _ ?_).trans card_univ
    intro x y e
    by_contra h
    have hi := dual_intersection B pair x y h
    rw [e, inter_self, rep] at hi
    omega
  · intro e he f hf h
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    obtain ⟨y, _, rfl⟩ := mem_image.mp hf
    exact dual_intersection B pair x y (fun eq => h (congrArg _ eq))

omit [Fintype P] [DecidableEq V] [DecidableEq P] in
/-- Excluding a single cardinality suffices because covers are monotone. -/
theorem cover_lower {t : ℕ} (ht : t ≤ Fintype.card V)
    (bad : ∀ U : Finset V, U.card = t → ¬ Covers B U)
    (T : Finset V) (h : Covers B T) : t < T.card := by
  by_contra! hle
  obtain ⟨U, sub, _, size⟩ := exists_subsuperset_card_eq (subset_univ T) hle
    (by simpa using ht)
  apply bad U size
  intro x
  obtain ⟨v, hv, hx⟩ := h x
  exact ⟨v, sub hv, hx⟩

theorem of_blocks (nv : Fintype.card V = 29028692) (np : Fintype.card P = 94249)
    (rep : ∀ x, (dualEdge B x).card = 5544)
    (pair : ∀ x y : P, x ≠ y → ∃! v, x ∈ B v ∧ y ∈ B v)
    (bad : ∀ U : Finset V, U.card = 5272 → ¬ Covers B U) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Finset (Finset V)),
      Fintype.card V = 29028692 ∧ H.card = 94249 ∧
      (∀ e ∈ H, e.card = 5544) ∧ LinearIntersecting H ∧
      ∀ T : Finset V, Transversal H T →
        5273 ≤ T.card ∧ Fintype.card V + H.card < (5544 + 1) * T.card := by
  obtain ⟨size, linear⟩ := dual_simple B (by decide : 1 < 5544) rep pair
  refine ⟨V, inferInstance, inferInstance, _, nv, size.trans np, ?_, linear, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    exact rep x
  · intro T h
    have lower := cover_lower B (by omega : 5272 ≤ Fintype.card V) bad T
      ((dual_transversal B T).mp h)
    omega

end ShanLinear
