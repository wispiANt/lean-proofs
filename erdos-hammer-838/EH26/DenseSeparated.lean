module

public import EH26.DenseFixed

/-! Connect branch separation of the flattened cohorts to actual
separation of the enriched paths. All four vertex and boundary tests
are covered by the exterior list built before pruning. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Registers.Process
open Laws Laws.Source Geo.Words.Game.Marker EH25.Geo
variable {X P : Type} {k d Z G : Nat} {s : Laws.Source X k d} {w : s.Sample}

/-- Any prefix of the enriched script by which the branches of the
slot are already separated is suitable. -/
def Before (w : s.Sample) (a : Nat) (ts : List (Test (Grid X))) :=
  (∃ us, s.questions w (s.mixed w) true = ts++us) ∧
  ∀ T, Occurs (Layout.trees w) T → ∀ x, Occurs T x → ∀ y, Occurs T y →
    Process.agrees ts x y = true → Process.agrees (s.pre w (a+1)) x y = true

namespace Album
variable (A : Album s ((k-1)*Z) P) (z : s.Cohort w) (i : s.Class w)
  (p : Pruning (Grid X)) (t : z.u.T i) (G : Nat) (hz : 0 < Z)
  (ts : Nat → List (Test (Grid X))) (past : ∀ a < (k-1)*Z, Before w a (ts a))

include past in
theorem away {a b u v : Nat} (hu : u ≤ z.last i p t) (hv : v ≤ z.last i p t)
    (e : Outside (A.B z i p t G hz) a b u v) :
    z.rep i p t v ∈ others (ts a) (z.tree i t) (z.rep i p t u) := by
  rw [other]
  refine ⟨z.rep_occurs i p t hv,fun h => ?_⟩
  have g := (past a e.1).2 _ (z.generated i t) _ (z.rep_occurs i p t hu)
    _ (z.rep_occurs i p t hv) h
  have n := (z.inlet i (a+1) t _ (z.rep_row i p t hu) _ (z.rep_row i p t hv)).mpr g
  exact e.2.2 ((A.B z i p t G hz).refines _ _
    (Nat.succ_le_succ (Nat.min_le_left _ _)) e.1 u hu v hv n.symm)

include past in
theorem expose_all (ok : A.Nonexceptional z i p t) :
    Exposed (A.cells z i p t G hz) (A.B z i p t G hz)
      (fun a u => A.exterior G (ts a) (z.tree i t) (z.rep i p t u)) := by
  constructor
  · intro a b u v hu hv e
    have g := A.away z i p t G hz ts past hu hv e
    have r := A.recorded z i p t e.2.1 hv (ok _ hv _ e.2.1)
    refine List.mem_flatMap.mpr ⟨_,g,List.mem_map.mpr ⟨b,List.mem_range.mpr e.2.1,?_⟩⟩
    change (A.seen b (path z i p t v)).getD _ = _
    rw [r]
    rfl
  · intro a u v hu hv e
    have g := A.away z i p t G hz ts past hu hv e
    refine List.mem_map.mpr ⟨_,g,?_⟩
    dsimp only
    rw [z.common i t _ (z.rep_occurs i p t hv)]
    rfl

include past in
theorem clear (ok : A.Nonexceptional z i p t)
    (er : ∀ u ≤ z.last i p t, p.erase (z.rep i p t u) = false)
    (free : ∀ a < (k-1)*Z, ∀ x, Occurs (z.tree i t) x →
      A.hit G p (ts a) a (z.tree i t) x ≠ true) :
    (A.cells z i p t G hz).Clear (A.B z i p t G hz) := by
  classical
  apply (A.expose_all z i p t G hz ts past ok).clear
  intro a ha u hu
  apply Exterior.observed _ _ (A.recorded z i p t ha hu (ok u hu a ha))
  rintro ⟨f,hf,w⟩
  exact free _ ha _ (z.rep_occurs i p t hu) (decide_eq_true
    ⟨f,hf,decide_eq_true ⟨er u hu,w⟩⟩)

end Album
end EH26.Dense
