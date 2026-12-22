module

public import EH26.TrajectoryMenu

/-! Identify the forecast tables with the actual played moves and
retain the old equalities on projected records. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory
open EH25.SweepPhysical EH25.SweepOnline EH26.Sweep.Scalar

variable {A B F Y : Type} [Lean.Grind.Field F] [LT F]

def Good (s : Schedule A) (D : Fragment) (v : Nat → Tape F) (i : Input Y Nat A)
    (ys : List Y) := Coherent D s (ys.map (logged i.label (v ∘ i.point)))

namespace Round
variable (l : Round A B) (D : Fragment)

omit [LT F] in
theorem moves_at (ts : l.Trace F) (nd : (ts.map Visit.pos).Nodup)
    (t) (m : t ∈ ts) : l.moves ts t.pos = t.move := by
  induction ts with
  | nil => simp at m
  | cons v ts ih =>
    obtain ⟨no,k⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|h
    · simp [moves]
    have ne : t.pos ≠ v.pos := fun e => no (List.mem_map.mpr ⟨_,h,e⟩)
    simpa [moves,ne] using ih k h

variable (v : Nat → Tape F) (i : Input Y Nat A) (r : Nat → A) (pol : l.Policy F)

omit [LT F] in
theorem actual (ts : l.Trace F) (nd : (ts.map Visit.pos).Nodup)
    (xs : List (l.Output D F Y))
    (seen : (l.stage D F).seen i r (l.castPolicy D pol) ts xs) :
    let j := (l.stage D F).nextInput i r (l.castPolicy D pol)
    xs.map (logged j.label (l.update v ts ∘ j.point)) = xs.map (l.sampleEntry D v i r pol) := by
  intro j
  apply List.map_congr_left
  intro x hx
  have mx : x ∈ orient (l.stage D F).back xs := by
    cases (l.stage D F).back <;> simpa [orient] using hx
  let t := Field.strip i ((l.field r pol).observe i x)
  have m : t ∈ ts := seen.subset (List.mem_map.mpr
    ⟨_,List.mem_map.mpr ⟨x,mx,rfl⟩,rfl⟩)
  apply Prod.ext
  · rfl
  change push (pad (l.moves ts t.pos)) (v t.pos) = push (pad t.move) (v t.pos)
  rw [l.moves_at ts nd t m]

omit [LT F] in
theorem projection (xs : List (l.Output D F Y))
    (h : ∀ x ∈ xs, i.label ((l.field r pol).old i x) = l.prior x.2) :
    (xs.map (l.sampleEntry D v i r pol)).map l.lower =
      (xs.map ((l.field r pol).old i)).map (logged i.label (v ∘ i.point)) := by
  erw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x hx
  exact Prod.ext (h x hx).symm rfl

theorem kept (s : Schedule A) (ts : l.Trace F) (nd : (ts.map Visit.pos).Nodup)
    (xs : List (l.Output D F Y))
    (h : (l.stage D F).retained i r (l.castPolicy D pol) ((l.grid D).menu (l.test D v i))
      (Good s D v i) ts xs) :
    Good (.play s l) D (l.update v ts) ((l.stage D F).nextInput i r (l.castPolicy D pol)) xs := by
  obtain ⟨old,coh,seen,m⟩ := h
  unfold Good
  erw [l.actual D v i r pol ts nd xs seen]
  refine ⟨?_,l.current D v i r pol xs coh⟩
  rw [l.projection D v i r pol xs m]
  exact old

end Round
end EH26.Trajectory
