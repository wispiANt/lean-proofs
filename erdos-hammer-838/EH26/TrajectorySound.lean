module

public import EH26.TrajectoryFormula

/-! Eliminate the passes backwards at the level of finite words. The
resulting scalar formula gives both a soundness proof for trajectories
and a transfer principle between models. No uniform length bound. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std
variable {A F E : Type} [Lean.Grind.Field F] [LT F] [Lean.Grind.Field E] [LT E]

def formula (n : Nat) : {A : Type} → Schedule A → Rule A → Sentence
  | _, .start, g => g (List.replicate n ())
  | _, .play s l, g => formula n s (l.wp g)

theorem blank {I : Type} (xs : List I) (v : I → Tape F) (h : ∀ i j k, v i j k = 0) :
    read (xs.map v) = empty (ops F) := by
  funext j i k
  simp only [read,List.getElem?_map,empty,Subst.zero]
  cases xs[i]? <;> simp [h]

theorem formula_iff (n : Nat) (s : Schedule A) (g : Rule A) :
    (formula n s g).holds (ops F) (empty (ops F)) ↔
      Wins (List.range n) s (interpret (F:=F) g (List.range n)) := by
  induction s with
  | start =>
    rw [formula,Wins,interpret,blank _ _ (fun _ _ _ => rfl),List.map_const',List.length_range]
  | play s l ih =>
    rw [formula,ih,l.wp_eq _ _ List.nodup_range]
    rfl

theorem Witness.sound {s : Schedule A} {g : Rule A} {c : Index → A} {v : Index → Tape F}
    (h : Witness s g c v) (n : Nat) :
    (formula n s g).holds (ops F) (empty (ops F)) := by
  induction s generalizing v with
  | start =>
    obtain ⟨xs,k,e⟩ := Index.word h.dense (List.replicate n ())
    have m := h.win xs k
    rw [e,blank xs v h.typed] at m
    exact m
  | play s l ih => exact ih h.previous

theorem Profile.transfer {s : Schedule A} {T : EndTest A} {c : Index → A} {v : Index → Tape E}
    (h : Profile s T c v) (tests : Checklist T) (dense : Index.painted c)
    (theory : ∀ p : Sentence, p.holds (ops E) (empty (ops E)) → p.holds (ops F) (empty (ops F)))
    (n : Nat) : Wins (List.range n) s (terminal (F:=F) T (List.range n)) := by
  rw [← tests.interpret_eq,← formula_iff]
  exact theory _ ((tests.witness h dense).sound n)

theorem Profile.ultra {J : Type} {U : Ultra J} {s : Schedule A} {T : EndTest A}
    {c : Index → A} {v : Index → Tape (U.Power F)}
    (h : Profile s T c v) (tests : Checklist T) (dense : Index.painted c)
    (n : Nat) : Wins (List.range n) s (terminal (F:=F) T (List.range n)) :=
  h.transfer tests dense (fun p => (U.elementary p (empty (ops F))).mp) n

theorem Profile.sound [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
    [LE E] [LawfulOrderLT E] [IsLinearOrder E] [Lean.Grind.OrderedRing E]
    {s : Schedule A} {T : EndTest A} {c : Index → A} {v : Index → Tape E}
    (h : Profile s T c v) (tests : Checklist T) (dense : Index.painted c)
    (ivt : P.IVT F) (ext : P.IVT E)
    (n : Nat) : Wins (List.range n) s (terminal (F:=F) T (List.range n)) :=
  h.transfer tests dense (fun p k => (P.check_correct ivt p).mp ((P.check_correct ext p).mpr k)) n

theorem all_lengths {s : Schedule A} {T : EndTest A} (tests : Checklist T) :
    Unbounded s F T ↔ ∀ n, Wins (List.range n) s (terminal (F:=F) T (List.range n)) := by
  constructor
  · intro h
    obtain ⟨c,k⟩ := Index.colored s
    obtain ⟨_,_,p⟩ := compact h c
    exact p.ultra tests k
  exact fun h n => ⟨n,Nat.le_refl _,h n⟩

end EH26.Trajectory
