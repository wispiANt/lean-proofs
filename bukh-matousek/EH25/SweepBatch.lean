module

public import EH25.SweepSchedule

@[expose] public section

/-! Collapse a consecutive block of decisions into a single pre-answer tree.
The public state can hold every triangle and answer, and legality of replies
uses the discrete record only. Histories may store terminal checks as well. -/
namespace EH25.SweepOrder

variable {E Z B C S : Type}

structure Game (E Z B C S : Type) where
  legal : E → C → B → Prop
  update : E → C → B → C
  save : E → C → S → Z → B → S

def Tree (Z B : Type) : Nat → Type
  | 0 => Unit
  | n+1 => Z × (B → Tree Z B n)

def Reply (B : Type) : Nat → Type
  | 0 => Unit
  | n+1 => B × Reply B n

def blank [Inhabited Z] : (n : Nat) → Tree Z B n
  | 0 => ()
  | n+1 => (default,fun _ => blank n)

namespace Game
variable (g : Game E Z B C S)

def play : List E → (C → S → Prop) → C → S → Prop
  | [], goal, c, s => goal c s
  | e::es, goal, c, s => ∃ z, ∀ b, g.legal e c b →
      play es goal (g.update e c b) (g.save e c s z b)

def allowed : (es : List E) → C → Reply B es.length → Prop
  | [], _, _ => True
  | e::es, c, (b,bs) => g.legal e c b ∧ allowed es (g.update e c b) bs

def follow : (es : List E) → C → S → Tree Z B es.length → Reply B es.length → C × S
  | [], c, s, _, _ => (c,s)
  | e::es, c, s, (z,f), (b,bs) =>
      follow es (g.update e c b) (g.save e c s z b) (f b) bs

def one (es : List E) (goal : C → S → Prop) (c : C) (s : S) : Prop :=
  ∃ tr : Tree Z B es.length, ∀ bs, g.allowed es c bs →
    let out := g.follow es c s tr bs
    goal out.1 out.2

def batch : List (List E) → (C → S → Prop) → C → S → Prop
  | [], goal, c, s => goal c s
  | es :: rest, goal, c, s => g.one es (batch rest goal) c s

theorem play_append (xs ys : List E) (goal : C → S → Prop) :
    g.play (xs ++ ys) goal = g.play xs (g.play ys goal) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [play, ih]

/-- The filler only covers branches starting with illegal answers.
Every legal branch must achieve the same continuation predicate. -/
theorem play_one [Inhabited Z] (es : List E) (goal : C → S → Prop) :
    g.play es goal = g.one es goal := by
  induction es with
  | nil =>
    funext c s
    exact propext ⟨fun p => ⟨(),fun _ _ => p⟩,fun ⟨_,ok⟩ => ok () trivial⟩
  | cons e es ih =>
    funext c s
    rw [play,ih]
    apply propext
    constructor
    · rintro ⟨z,ok⟩
      have existsBranch (b : B) : ∃ tr : Tree Z B es.length, g.legal e c b →
          ∀ bs, g.allowed es (g.update e c b) bs →
            let out := g.follow es (g.update e c b) (g.save e c s z b) tr bs
            goal out.1 out.2 := by
        by_cases h : g.legal e c b
        · obtain ⟨tr,success⟩ := ok b h
          exact ⟨tr,fun _ => success⟩
        · exact ⟨blank _,fun p => False.elim (h p)⟩
      obtain ⟨branches,hb⟩ := Classical.axiomOfChoice existsBranch
      refine ⟨(z,branches), ?_⟩
      rintro ⟨b,bs⟩ ⟨legal,rest⟩
      exact hb b legal bs rest
    · rintro ⟨⟨z,f⟩,success⟩
      exact ⟨z,fun b legal => ⟨f b,fun bs rest => success (b,bs) ⟨legal,rest⟩⟩⟩

theorem play_batch [Inhabited Z] (xs : List (List E)) (goal : C → S → Prop) :
    g.play xs.flatten goal = g.batch xs goal := by
  induction xs with
  | nil => rfl
  | cons es rest ih =>
    rw [List.flatten_cons, play_append, ih, play_one]
    rfl

end Game

variable {A : Type} {t req : Pattern A}

theorem Valid.unique (h : Valid t req 3) {xs ys : List (Event A)}
    (p : xs.Pairwise (rel t)) (q : ys.Pairwise (rel t)) (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (by simpa using same y)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (by simpa using same x)
    | cons y ys =>
      obtain ⟨px,ps⟩ := List.pairwise_cons.mp p
      obtain ⟨qy,qs⟩ := List.pairwise_cons.mp q
      have eq : x = y := by
        apply Classical.byContradiction
        intro ne
        have hy := (same y).mpr (by simp)
        have hx := (same x).mp (by simp)
        exact h.noCycle (px y ((List.mem_cons.mp hy).resolve_left (Ne.symm ne)))
          (qy x ((List.mem_cons.mp hx).resolve_left ne))
      subst y
      refine congrArg (List.cons x) (ih ps qs ?_)
      intro z
      by_cases e : z = x
      · subst z
        exact iff_of_false (fun m => h.noCycle (px x m) (px x m))
          (fun m => h.noCycle (qy x m) (qy x m))
      simpa [e] using same z

/-- A check on three repetitions suffices for every length, with exactly
the same strategy existence as any chronological listing realizing t. -/
theorem checked_game [DecidableEq A] [Inhabited Z]
    (l : List A) (full : ∀ a, a ∈ l) (nd : l.Nodup)
    (passed : check l t req) (n : Nat) (xs : List (Event A))
    (p : xs.Pairwise (rel t)) (all : ∀ x : Event A, x ∈ xs ↔ x.1 < n)
    (g : Game (Event A) Z B C S) (goal : C → S → Prop) :
    g.play xs goal = g.batch (runs l t n) goal := by
  have h := (check_iff l full _ _).mp passed
  rw [h.unique p (h.sorted_runs full nd n)
    (fun x => (all x).trans (h.runs_mem full n x).symm), Game.play_batch]

end EH25.SweepOrder
