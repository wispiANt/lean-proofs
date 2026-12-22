module

public import EH26.RenderColumns

/-! Complete enumeration for a fixed slope order. No bound on the
number of available triangle moves is used. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar RealPlane EH25.Opt

variable {k c : Nat} {A : Nat → Code}

def candidates (k c : Nat) (A : Nat → Code) : List Schedule :=
  (List.range ((boundaries c A).length+1)).flatMap fun d =>
    (tables 0 (fun _ => Code.stages k) (List.range d)).flatMap fun l =>
    (tables skip (fun _ => columns c A) (List.range d)).map fun f => ⟨d,l,fun r t => f t r⟩

def arenas (k c : Nat) (A : Nat → Code) : List (Arena k c A) :=
  (candidates k c A).filterMap fun s =>
    if h : s.OK k c A then some (Schedule.arena h) else none

theorem listed {s : Schedule} (m : s ∈ candidates k c A) (h : s.OK k c A) :
    Schedule.arena h ∈ arenas k c A :=
  List.mem_filterMap.mpr ⟨s,m,by simp only [dif_pos h]⟩

def recordedColumn (a : Arena k c A) (t : Nat) : Column := if t < a.stop then column a t else skip

def clip (a : Arena k c A) : Schedule where
  stop := a.stop
  level t := if t < a.stop then a.level t else 0
  data r t := recordedColumn a t r

theorem clip_q (a : Arena k c A) (r : Nat) (hr : r < c) (t x : Nat) (hx : x ≤ (A r).last) :
    (clip a).q r t x = a.tree r t x := by
  by_cases ht : t < a.stop
  · simp [Schedule.q,clip,recordedColumn,column,hr,ht,hx]
  · have eq : a.tree r t x = 0 :=
      Nat.eq_zero_of_not_pos (fun h => ht ((a.refine _ hr).finite _ _ hx h).1)
    simp [Schedule.q,clip,ht,eq]

theorem clip_ok (a : Arena k c A) (h : Small a) : (clip a).OK k c A :=
  Schedule.ok_of a h rfl (fun _ ht => if_pos ht) (clip_q a)

theorem clip_mem (a : Arena k c A) (h : Small a) (d : a.stop ≤ (boundaries c A).length) :
    clip a ∈ candidates k c A := by
  simp only [candidates,List.mem_flatMap,List.mem_range,List.mem_map,Nat.lt_succ_iff,
    tables_iff _ _ _ List.nodup_range]
  refine ⟨a.stop,d,(clip a).level,⟨?_,?_⟩,recordedColumn a,⟨?_,?_⟩,rfl⟩
  · intro t ht
    simp only [clip,if_pos ht,Code.stages,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨(h.stages t ht).2,(h.stages t ht).1⟩
  · exact fun t ht => if_neg ht
  · intro t ht
    rw [recordedColumn,if_pos ht]
    exact column_mem a h t
  · exact fun t ht => if_neg ht

def trim (g : Win k c A) (h : Small g.arena) : Win k c A where
  arena := Schedule.arena (clip_ok g.arena h)
  give := g.give
  point := g.point
  band := g.band
  publicMove w v hw hv t hist := by
    apply g.publicMove w v hw hv t
    intro r hr s hs
    rw [← clip_q _ r hr s _ (hw r hr),← clip_q _ r hr s _ (hv r hr)]
    exact hist r hr s hs
  plays w hw r hr :=
    transport (g.plays w hw r hr) (hw r hr) (clip_q g.arena r hr) (fun _ _ _ _ => rfl)
  separated := g.separated

theorem arenas_iff : (∃ a ∈ arenas k c A, a.Won) ↔ Nonempty (Win k c A) := by
  constructor
  · rintro ⟨a,_,h⟩
    exact ⟨(Arena.win h).choose⟩
  · rintro ⟨g⟩
    have h : Small g.compact.arena := g.arena.small
    exact ⟨_,listed (clip_mem g.compact.arena h (capacity g.arena)) (clip_ok _ h),
      (trim g.compact h).won⟩

end EH26.Geo.Words.Game.Render
