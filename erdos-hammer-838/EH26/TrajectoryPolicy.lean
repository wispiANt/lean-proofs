module

public import EH26.TrajectoryDense

/-! Realize a nested pre-answer choice predicate with one policy over
the pass. The first reply selects the policy for all later visits. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.Round
open EH25.SweepPhysical EH26.Sweep.Scalar
open scoped Classical

variable {A B F : Type} (l : Round A B) [Lean.Grind.Field F]
    (r : Nat → A)

def Traverse : List Nat → (l.Trace F → Prop) → Prop
  | [], g => g []
  | i::is, g => ∃ z : Vec F l.width, ∀ b, l.prior b = r i →
      Traverse is (fun ts => g (⟨i,z,b⟩::ts))

def combine (z : Vec F l.width) (next : B → l.Policy F) : l.Policy F where
  start := []
  propose h i := match h with
    | [] => z
    | t::hs => (next t.reply).propose hs i
  save h i m b := match h with
    | [] => ⟨i,m,b⟩ :: (next b).start
    | t::hs => t :: (next t.reply).save hs i m b

omit [Lean.Grind.Field F] in
theorem remaining (z : Vec F l.width) (next : B → l.Policy F)
    (t : Visit Nat (Vec F l.width) B) (h : l.Trace F) (is : List Nat) (ts : l.Trace F)
    (k : (l.field r (l.combine z next)).Played (t::h) is ts) :
    (l.field r (next t.reply)).Played h is ts := by
  induction is generalizing ts h with
  | nil => cases k; exact .done _
  | cons i is ih =>
    cases k with
    | visit legal played =>
      exact .visit legal (ih _ _ played)

theorem policy (is : List Nat) (g : l.Trace F → Prop) (h : l.Traverse r is g) :
    ∃ pol : l.Policy F, ∀ ts, (l.field r pol).Played pol.start is ts → g ts := by
  let idle : l.Policy F := ⟨[],fun _ _ _ => 0,fun h _ _ _ => h⟩
  induction is generalizing g with
  | nil => exact ⟨idle,fun _ k => by cases k; exact h⟩
  | cons i is ih =>
    obtain ⟨z,k⟩ := h
    have t (b : B) : ∃ p : l.Policy F, l.prior b = r i →
        ∀ ts, (l.field r p).Played p.start is ts → g (⟨i,z,b⟩::ts) := by
      by_cases e : l.prior b = r i
      · obtain ⟨p,w⟩ := ih _ (k b e)
        exact ⟨p,fun _ => w⟩
      exact ⟨idle,fun y => False.elim (e y)⟩
    obtain ⟨next,m⟩ := Classical.axiomOfChoice t
    refine ⟨l.combine z next,fun ts played => ?_⟩
    cases played with
    | @visit _ _ _ b _ legal h =>
      exact m b legal _ (l.remaining r z next ⟨i,z,b⟩ (next b).start _ _ h)

omit [Lean.Grind.Field F] in
theorem record_at (ts : l.Trace F) (nd : (ts.map Visit.pos).Nodup) (t)
    (m : t ∈ ts) : l.records ts t.pos = t.reply := by
  induction ts with
  | nil => simp at m
  | cons v ts ih =>
    obtain ⟨no,k⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|h
    · simp [records]
    have ne : t.pos ≠ v.pos := fun e => no (List.mem_map.mpr ⟨_,h,e⟩)
    simpa [records,ne] using ih k h

theorem at_position {pol : l.Policy F} {is : List Nat} {ts : l.Trace F}
    (h : (l.field r pol).Played pol.start is ts) (nd : is.Nodup)
    (i : Nat) (m : i ∈ is) :
    (⟨i,l.moves ts i,l.records ts i⟩ : Visit Nat (Vec F l.width) B) ∈ ts := by
  have eq := (l.field r pol).positions h
  rw [← eq] at nd m
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp m
  rw [l.moves_at ts nd t mem,l.record_at ts nd t mem]
  exact mem

end EH26.Trajectory.Round
