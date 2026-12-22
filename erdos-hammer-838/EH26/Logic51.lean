module

public import EH26.Def51
public import EH26.Logic51Join

/-! Boolean operations, reindexing and a field quantifier
for local mixed predicates. All free group parameters stay fixed
as the scalar argument varies. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Local51
open Std Cells Cell48 Natural Logic51
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {K X Y : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K] {A : Params K}
  {E : X → Env K} {E' : Y → Env K} {p q : X → Prop}

theorem Def.both (hp : Def A E p) (hq : Def A E q) :
    Def A E (fun x => p x ∧ q x) := by
  obtain ⟨e,u,φ,he,hφ⟩ := hp
  obtain ⟨k,v,ψ,hk,hψ⟩ := hq
  refine ⟨join e k,interleave u v,.both
    (Valued.rename (interleave left (right ∘ left)) left φ)
    (Valued.rename (interleave left (right ∘ right)) right ψ),?_,?_⟩
  · intro d i j
    unfold join
    split
    · exact he _ _ _
    · exact hk _ _ _
  intro x
  have l := merge (first (E x) (join e k)) (chain (second (E x) (join e k)) (first e k))
  have r := merge (first (E x) (join e k)) (chain (second (E x) (join e k)) (second e k))
  exact and_congr ((hφ x).trans
    (Valued.rename_iff (Natural.value K) l (first u v) φ).symm)
    ((hψ x).trans (Valued.rename_iff (Natural.value K) r (second u v) ψ).symm)

theorem Def.neg (hp : Def A E p) : Def A E (fun x => ¬ p x) := by
  obtain ⟨e,u,φ,he,hφ⟩ := hp
  exact ⟨e,u,.neg φ,he,fun x => not_congr (hφ x)⟩

theorem Def.ex {p : X → K → Prop} (h : Def A (push E) (fun x => p x.1 x.2)) :
    Def A E (fun x => ∃ z, p x z) := by
  obtain ⟨e,u,φ,he,hφ⟩ := h
  refine ⟨e,u,.exF (Valued.rename (interleave (Valued.bump left)
    (fun i => right i + 1)) id φ),he,fun x => ?_⟩
  rw [Valued.Formula.holds]
  exact exists_congr fun z => (hφ (x,z)).trans
    (Valued.rename_iff (Natural.value K) (binder (E x) e z) (Valued.Reads.id u) φ).symm

theorem Def.reindex (hp : Def A E p) (g : Y → X) (r : Nat → Nat)
    (h : ∀ y, Valued.Reads r (E' y) (E (g y))) : Def A E' (fun y => p (g y)) := by
  obtain ⟨e,u,φ,he,hφ⟩ := hp
  refine ⟨e,u,Valued.rename (interleave (left ∘ r) right) id φ,he,fun y => ?_⟩
  have read := merge (chain (first (E' y) e) (h y)) (second (E' y) e)
  exact (hφ _).trans
    (Valued.rename_iff (Natural.value K) read (Valued.Reads.id u) φ).symm

end EH26.Frame.Local51
