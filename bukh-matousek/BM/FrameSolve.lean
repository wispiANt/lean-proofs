module

public import BM.FrameGrowth

@[expose] public section

/-! Invert a triangular evaluation table. The entries of the solution are
definable in every environment which names the table and the given data. -/
namespace BM.Pivot
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
variable {F I J : Type} [Lean.Grind.Field F] [LT F]

def Known (fs : List (Row I F)) (ps : List I) (a : F) :=
  ∀ (X : Type) (e : X → Env F), (∀ i ∈ ps, ∀ f ∈ fs, Graph e (fun _ => f i)) →
    Graph e (fun _ => a)

variable {fs : List (Row I F)} {ps : List I}

theorem Named.known {f : Row I F} (b : Named fs ps f) {i : I} (m : i ∈ ps) :
    Known fs ps (f i) := by
  intro X e a
  rcases b with b|⟨p,b,rfl⟩
  · exact b.graph (fun _ => i) (a i m) a
  exact (Graph.zero _).sub (b.graph (fun _ => i) (a i m) a)

def combination (ks : List J) (u : J → Row I F) (c : J → F) : Row I F :=
  fun i => Frame.total ks (fun j => u j i * c j)

omit [LT F] in
theorem combination_congr {ks : List J} {c d : J → F} (u : J → Row I F)
    (a : ∀ j ∈ ks, c j = d j) : combination ks u c = combination ks u d := by
  induction ks with
  | nil => rfl
  | cons j js ih =>
    have t := ih (fun i m => a i (List.mem_cons_of_mem _ m))
    funext x
    change u j x * c j + combination js u c x = u j x * d j + combination js u d x
    rw [a j (.head _),t]

omit [LT F] in
theorem span_combination (ks : List J) (u : J → Row I F) (c : J → F)
    (h : ∀ i, Span fs (u i)) : Span fs (combination ks u c) := by
  induction ks with
  | nil => exact .zero
  | cons j js ih =>
    have e : combination (j::js) u c =
        fun i => combination js u c i - (0 - c j * u j i) := by
      funext i; simp only [combination,Frame.total_cons]; grind
    rw [e]
    exact ih.sub (Span.zero.sub ((h j).scale _))

theorem triangle [LT J] [DecidableEq J] (ks : List J) (inc : ks.Pairwise (· < ·))
    (nd : ks.Nodup) (t : J → I) (u : J → Row I F)
    (diag : ∀ i, u i (t i) ≠ 0) (zero : ∀ i j, i < j → u j (t i) = 0)
    (ku : ∀ i j, Known fs ps (u i (t j))) (f : Row I F)
    (kf : ∀ i, Known fs ps (f (t i))) :
    ∃ c, (∀ i, Known fs ps (c i)) ∧ ∀ i ∈ ks, f (t i) = combination ks u c (t i) := by
  induction ks generalizing f with
  | nil => exact ⟨fun _ => 0,fun _ _ e _ => Graph.zero e,by simp⟩
  | cons j js ih =>
    obtain ⟨lt,s⟩ := List.pairwise_cons.mp inc
    obtain ⟨out,d⟩ := List.nodup_cons.mp nd
    let a := f (t j) / u j (t j)
    have ka : Known fs ps a :=
      fun X e k => (kf j X e k).div (ku j j X e k) (fun _ => diag j)
    obtain ⟨c,kc,eq⟩ := ih s d (fun x => f x - u j x * a)
      (fun i X e k => (kf i X e k).sub ((ku j i X e k).mul (ka X e k)))
    let w := fun i => if i = j then a else c i
    have wj : w j = a := ite_eq_left rfl
    have rest : combination js u w = combination js u c := by
      apply combination_congr
      intro i m; exact ite_eq_right (by intro h; subst i; contradiction)
    refine ⟨w,fun i => ?_,?_⟩
    · unfold w
      split
      · exact ka
      exact kc i
    intro i mi
    change f (t i) = u j (t i) * w j + combination js u w (t i)
    rw [wj,rest]
    rcases List.mem_cons.mp mi with rfl|m
    · have z : combination js u c (t i) = 0 :=
        Frame.total_zero js _ (fun k m => by rw [zero _ _ (lt k m),Semiring.zero_mul])
      rw [z]; unfold a; have := diag i; grind
    have := eq i m
    grind

end BM.Pivot
