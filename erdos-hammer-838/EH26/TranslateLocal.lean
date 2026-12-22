module

public import EH26.AssembleRank
public import EH26.TrajectorySearch

/-! One bounded single-copy schedule per slot. The adversary reports only
the child number, including zero for a skip. Records keep the possible
leaves, without requiring a decision about any field coordinate. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

/-- The actual maximum alphabet size suffices for the calendar, replies
and triangle coordinates. Keep a spare slot when the family is empty. -/
def width (u : Family) := u.types.foldr (fun a b => max a.last b) 0 + 1

theorem width_pos (u : Family) : 0 < width u := Nat.succ_pos _

abbrev Node (u : Family) := Slot u × Fin (width u)
abbrev Place (u : Family) := Event (Slot u)
abbrev Visit (u : Family) := Event (Node u)
abbrev Label (u : Family) := Slot u → Schedule
abbrev Board (u : Family) := Raw (Node u) (Slot u) (Label u)
abbrev Bit (u : Family) := Fin (width u + 1)
abbrev Record (u : Family) := Slot u → Nat → Bool
abbrev Move (u : Family) (F : Type) := Bit u → Vec F 6
abbrev Saved (u : Family) (F : Type) := Node u → Move u F
abbrev Bands (u : Family) (F : Type) := Slot u → Vec F 2
abbrev Point2 (F : Type) := Vec F 2

def kind (d : Slot u) := u.types.get d

theorem kind_lt (d : Slot u) : (kind d).last < width u := by
  have h (xs : List EH25.Opt.Code) (a : EH25.Opt.Code) (m : a ∈ xs) :
      a.last ≤ xs.foldr (fun s b => max s.last b) 0 := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rcases List.mem_cons.mp m with eq|hm
      · subst a; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)
  exact Nat.lt_succ_of_le (h _ _ (List.get_mem u.types d))

def good (d : Slot u) (s : Schedule) :=
  s.OK u.k 1 (fun _ => kind d) ∧ s.stop ≤ width u ∧
    ∀ t < s.stop, ∀ x ≤ (kind d).last, s.q 0 t x ≤ width u

instance (d : Slot u) (s : Schedule) : Decidable (good d s) := by
  unfold good
  infer_instance

def blankSchedule : Schedule := ⟨0,fun _ => 0,fun _ _ _ => 0⟩
def choices (d : Slot u) :=
  (Render.candidates u.k 1 (fun _ => kind d)).filter fun s => decide (good d s)

def labels (u : Family) : List (Label u) :=
  (EH25.Opt.tables blankSchedule
    (fun i => if h : i < u.types.length then choices (u:=u) ⟨i,h⟩ else [])
    (List.range u.types.length)).map fun g d => g d.val

theorem labels_iff (l : Label u) : l ∈ labels u ↔ ∀ d, l d ∈ choices d := by
  simp only [labels,List.mem_map,tables_iff _ _ _ List.nodup_range,List.mem_range]
  constructor
  · rintro ⟨g,⟨h,_⟩,rfl⟩ d
    simpa only [dif_pos d.isLt] using h d.val d.isLt
  · intro h
    refine ⟨fun i => if hi : i < u.types.length then l ⟨i,hi⟩ else blankSchedule,
      ⟨fun i hi => ?_,fun i hi => dif_neg hi⟩,?_⟩
    · simp only [dif_pos hi,h]
    · funext d; simp only [dif_pos d.isLt]

theorem good_of {l : Label u} (m : l ∈ labels u) (d : Slot u) : good d (l d) :=
  of_decide_eq_true (List.mem_filter.mp ((labels_iff l).mp m d)).2

theorem refine_of {d : Slot u} {s : Schedule} (h : good d s) :
    Refinement u.k s.stop s.level (kind d) (s.q 0) :=
  (Schedule.arena h.1).refine 0 (by decide)

theorem bound_of {d : Slot u} {s : Schedule} (h : good d s) {x : Nat}
    (hx : x ≤ (kind d).last) (t : Nat) : s.q 0 t x ≤ width u := by
  by_cases p : 0 < s.q 0 t x
  · exact h.2.2 t (Schedule.timed p) x hx
  · omega

def height (l : Label u) (a : Node u) :=
  if a.2.val < (l a.1).stop then (l a.1).level a.2 else 0

def precedence (u : Family) : Rule (Node u) (Label u) := fun l k ord a b =>
  decide (height k b < height l a ∨ (ord = .eq ∧ a.1 = b.1 ∧ a.2.val < b.2.val))

def response (l : Label u) (a : Node u) (x : Nat) :=
  (l a.1).q 0 a.2 x

def possible (l : Label u) (a : Node u) (c : Record u) (b : Bit u) :=
  ∃ x ≤ (kind a.1).last, c a.1 x = true ∧ response l a x = b.val

instance (l : Label u) (a : Node u) (c : Record u) (b : Bit u) :
    Decidable (possible l a c b) := by unfold possible; infer_instance

def legal (l : Label u) (a : Node u) (c : Record u) (b : Bit u) :=
  possible l a c b ∨ ¬∃ j ∈ List.finRange (width u+1), possible l a c j

instance (l : Label u) (a : Node u) (c : Record u) (b : Bit u) :
    Decidable (legal l a c b) := by unfold legal; infer_instance

def update (l : Label u) (a : Node u) (c : Record u) (b : Bit u) : Record u :=
  fun d x => c d x && decide (d = a.1 → response l a x = b.val)

def store {F} (a : Node u) (s : Saved u F) (z : Move u F) : Saved u F :=
  fun i => if i = a then z else s i

noncomputable def localGame (u : Family) :
    Local (Node u) (Label u) (Move u R) (Bit u) (Record u) (Saved u R) where
  game l := ⟨legal l,update l,fun a _ s z _ => store a s z⟩
  startC _ _ _ := true
  startS _ _ _ _ := (Field.Uni.ops R).int 0
  live l a c := by
    by_cases h : ∃ j ∈ List.finRange (width u+1), possible l a c j
    · exact ⟨_,Or.inl h.choose_spec.2⟩
    · exact ⟨0,Or.inr h⟩

def nodes (u : Family) :=
  Render.unique (EH25.SweepCodes.product (List.finRange u.types.length) (List.finRange (width u)))

theorem all_nodes (a : Node u) : a ∈ nodes u :=
  (Render.distinct _).2 a |>.mpr (prod_mem (Sweep.Pivot.fin_mem a.1) (Sweep.Pivot.fin_mem a.2))

end EH26.Geo.Words.Game.Translate
