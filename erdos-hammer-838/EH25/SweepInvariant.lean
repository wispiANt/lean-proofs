module

public import EH25.SweepTrajectory

/-! Representatives, orientation changes, and the old invariant. -/

@[expose] public section
namespace EH25.SweepOnline
variable {A B X Y S C : Type} {d : Nat}

/-- At most one representative per block, in increasing physical order. -/
inductive Picks : List Y → List (List Y) → Prop where
  | nil : Picks [] []
  | skip {ys bs} (b : List Y) : Picks ys bs → Picks ys (b::bs)
  | keep {y ys b bs} : y ∈ b → Picks ys bs → Picks (y::ys) (b::bs)

namespace Picks
variable {ys zs : List Y} {bs cs : List (List Y)}

theorem flatten (p : Picks ys bs) : ys.Sublist bs.flatten := by
  induction p with
  | nil => exact List.Sublist.refl _
  | skip _ _ ih => exact List.sublist_append_of_sublist_right ih
  | keep h _ ih => exact List.cons_sublist_iff.mpr ⟨_,_,rfl,h,ih⟩

theorem append (p : Picks ys bs) (q : Picks zs cs) : Picks (ys ++ zs) (bs ++ cs) := by
  induction p with
  | nil => exact q
  | skip b _ ih => exact .skip b ih
  | keep h _ ih => exact .keep h ih

theorem reverse (p : Picks ys bs) : Picks ys.reverse bs.reverse := by
  induction p with
  | nil => exact .nil
  | skip b _ ih => simpa using ih.append (.skip b .nil)
  | keep h _ ih => simpa using ih.append (.keep h .nil)

theorem extend (p : Picks ys bs) (sub : bs.Sublist cs) : Picks ys cs := by
  induction sub generalizing ys with
  | slnil => exact p
  | cons b _ ih => exact .skip b (ih p)
  | cons_cons b _ ih =>
    cases p with
    | skip _ h => exact .skip b (ih h)
    | keep m h => exact .keep m (ih h)

theorem map_pick (es : List X) (slot : X → List Y) (f : X → Y)
    (inside : ∀ e ∈ es, f e ∈ slot e) : Picks (es.map f) (es.map slot) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    exact .keep (inside e (by simp)) (ih (fun x h => inside x (by simp [h])))

end Picks

def orient (back : Bool) (xs : List X) := if back then xs.reverse else xs

theorem Picks.orient_picks {ys : List Y} {bs : List (List Y)} (p : Picks ys bs) (back : Bool) :
    Picks (orient back ys) (orient back bs) := by
  cases back
  · exact p
  exact p.reverse

theorem orient_twice (back : Bool) (xs : List X) : orient back (orient back xs) = xs := by
  cases back <;> simp [orient]

theorem orient_iff {xs ys : List X} {back : Bool} :
    (orient back xs).Sublist (orient back ys) ↔ xs.Sublist ys := by
  cases back <;> simp [orient]

theorem orient_map (back : Bool) (f : X → Y) (xs : List X) :
    (orient back xs).map f = orient back (xs.map f) := by
  cases back <;> simp [orient]

def Complete (label : Y → A) (bs : List (List Y)) :=
  ∀ b ∈ bs, ∀ a, ∃ y ∈ b, label y = a

structure Invariant (label : Y → A) (old : List Y → Prop) (bs : List (List Y)) : Prop where
  complete : Complete label bs
  holds : ∀ ys, Picks ys bs → old ys

theorem Complete.finish {label : Y → A} {bs : List (List Y)} (c : Complete label bs)
    (w : List A) (long : w.length ≤ bs.length) :
    ∃ ys, Picks ys bs ∧ ys.map label = w := by
  induction w generalizing bs with
  | nil => exact ⟨[],Picks.nil.extend (List.nil_sublist bs),rfl⟩
  | cons a w ih =>
    cases bs with
    | nil => simp at long
    | cons b bs =>
      obtain ⟨y,hy,eq⟩ := c b (by simp) a
      obtain ⟨ys,p,letters⟩ :=
        ih (bs := bs) (fun z hz => c z (by simp [hz])) (by simpa using long)
      exact ⟨y::ys,Picks.keep hy p,by simp [letters,eq]⟩

theorem Step.blocks {g : Step S X B C} {s : S} {xs : List X} {ts : List (Turn S X B)}
    (h : g.Played s xs ts) : ts.map (fun t => t.1.2) = xs := by
  induction xs generalizing s ts with
  | nil =>
    have : ts = [] := h
    simp [this]
  | cons x xs ih =>
    cases ts with
    | nil => exact False.elim h
    | cons t ts =>
      obtain ⟨⟨s',y⟩,b⟩ := t
      obtain ⟨rfl,rfl,rest⟩ := h
      exact congrArg (List.cons _) (ih rest)

theorem Step.Uniform.sub {g : Step S X B C} {ys zs : List (Entry S X C B d)}
    (u : g.Uniform ys) (p : zs.Sublist ys) : g.Uniform zs :=
  fun ps qs a b fs gs h k => u ps qs a b fs gs (h.trans p) (k.trans p)

end EH25.SweepOnline
