module

public import EH26.SweepPairs

/-! Word predicates and existential track projection, used for index
quantifiers after assigning finite local truth tables. -/

@[expose] public section
namespace EH26.Sweep
variable {X Y : Type}

namespace DFA
variable (d : DFA X)

def relabel (f : Y → X) : DFA Y where
  Q := d.Q
  size := d.size
  cover := d.cover
  start := d.start
  step q y := d.step q (f y)
  final := d.final

@[simp] theorem relabel_accepts (f : Y → X) (xs : List Y) :
    (d.relabel f).accepts xs = d.accepts (xs.map f) := by
  have aux (q : d.Q) : (d.relabel f).read q xs = d.read q (xs.map f) := by
    induction xs generalizing q with
    | nil => rfl
    | cons x xs ih => exact ih _
  exact congrArg d.final (aux d.start)

def neg : DFA X := { d with final := fun q => !d.final q }

@[simp] theorem neg_accepts (xs : List X) : d.neg.accepts xs = !d.accepts xs := rfl

def hit (f : X → Bool) : DFA X where
  Q := Bool
  size := 2
  cover := coverList [false,true] (by intro b; cases b <;> simp)
  start := false
  step q x := q || f x
  final := id

@[simp] theorem hit_accepts (f : X → Bool) (xs : List X) :
    (hit f).accepts xs = xs.any f := by
  have aux (q : Bool) : (hit f).read q xs = (q || xs.any f) := by
    induction xs generalizing q with
    | nil => simp; rfl
    | cons x xs ih => erw [read_cons,ih]; simp [hit,Bool.or_assoc]
  exact (aux false).trans (Bool.false_or _)

def bits : Enum Bool := ⟨[false,true],by intro b; cases b <;> simp⟩

def avoid (f g : X → Bool) : DFA X :=
  (Pairs.machine (bits.prod bits) (fun _ => true) (fun a b => !(a.1 && b.2))).relabel
    (fun x => (f x,g x))

theorem avoid_iff (f g : X → Bool) (xs : List X) :
    (avoid f g).accepts xs = true ↔
      xs.Pairwise (fun a b => ¬ (f a = true ∧ g b = true)) := by
  simp only [avoid,relabel_accepts,Pairs.correct,Pairs.Good,List.pairwise_map,
    Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true]
  simp

/-- Projection over an arbitrary Boolean track.
Track validity is imposed by the automaton before projection. -/
def project (e : DFA (X × Bool)) : DFA X :=
  (Guess.forget bits e).machine.flip

theorem project_range (e : DFA (X × Bool)) (n : Nat) (f : Nat → X) :
    (project e).accepts ((List.range n).map f) = true ↔
      ∃ b : Nat → Bool, e.accepts ((List.range n).map fun i => (f i,b i)) = true := by
  rw [project,flip_accepts]
  rw [← show (Guess.forget bits e).check ((List.range n).map f) =
        (Guess.forget bits e).machine.accepts ((List.range n).map f).reverse from rfl]
  rw [Guess.forget_correct]
  exact Guess.scan_map _ List.nodup_range f _

def singleton (f : X → Bool) := (hit f).combine (avoid f f) (· && ·)

theorem singleton_range (f : X → Bool) (n : Nat) (xs : Nat → X) :
    (singleton f).accepts ((List.range n).map xs) = true ↔
      ∃ i, i < n ∧ ∀ j, j < n → f (xs j) = decide (i = j) := by
  simp only [singleton,combine_accepts,Bool.and_eq_true,hit_accepts,List.any_map,List.any_eq_true,Function.comp_apply,
    List.mem_range,avoid_iff,List.pairwise_map,pairs_range]
  constructor
  · rintro ⟨⟨i,hi,hit⟩,avoid⟩
    refine ⟨i,hi,fun j hj => ?_⟩
    by_cases e : i = j
    · simpa [e] using hit
    rw [decide_eq_false e]
    apply Bool.eq_false_iff.mpr
    intro other
    rcases Nat.lt_or_gt_of_ne e with h | h
    · exact avoid i j h hj ⟨hit,other⟩
    · exact avoid j i h hi ⟨other,hit⟩
  · rintro ⟨i,hi,e⟩
    refine ⟨⟨i,hi,by simp [e i hi]⟩,?_⟩
    intro j k lt hk h
    rw [e j (Nat.lt_trans lt hk),e k hk] at h
    have l := of_decide_eq_true h.1
    have r := of_decide_eq_true h.2
    omega

end DFA
end EH26.Sweep
