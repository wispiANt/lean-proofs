module

public import EH26.Cut51
public import EH26.Logic51Finish
public import EH26.Matrix51
public import EH26.Move51

/-! Express the existential move over the cut ending at the
current reserve block. The incoming tuple remains free. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Transition51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]
open Local51
open Move51
variable (D : Ready P) (f : Map P.N.F K) (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K)
  (S : Span50.Samples D) (ps : Polys P) (φ : Index → B → Map P.N.F K)

omit [DecidableEq B] in
theorem allowedAll {X : Type} {C : Params K} {E : X → Env K}
    (bs : List B) (full : ∀ b, b ∈ bs) (allow : B → Prop) (p : X → B → Prop)
    (h : ∀ b, Def C E (fun x => p x b)) :
    Def C E (fun x => ∀ b, allow b → p x b) := by
  have k (b : B) : Def C E (fun x => allow b → p x b) := by
    by_cases a : allow b
    · simp only [a,true_implies]; exact h b
    simp only [a,false_implies]
    exact Def.truth
  exact (allList bs (fun x b => allow b → p x b) (fun b _ => k b)).congr (by simp [full])

theorem body_def (i : Index) (hs : List Index) {X : Type} {E : X → Env K}
    {y : X → List K} {w : X → Fin (count P) → K}
    (hy : Tuple (Cut51.params D f i) E y P.N.vs.length)
    (hw : ∀ j, Fn (Cut51.params D f i) E (fun x => w x j)) :
    Def (Cut51.params D f i) E (fun x => body D f ivK S ps φ i hs (y x) (w x)) := by
  let M := Scheme50.actual D f ivK S ps φ
  have a := Cut51.data_ok D f i
  have ho := out_tuple (P:=P) hw
  have hz := z_fn (P:=P) hw
  unfold body
  dsimp only
  apply Def.both
  · unfold Cert50.Scheme.offered
    apply allowedAll l.new l.allB
    exact fun b => a.option ivK S b ps (ho b) hz (M.optionQ i b) (M.optionCol i b)
  apply allList
  intro j _
  unfold Cert50.Scheme.safe
  apply allowedAll l.new l.allB
  exact fun b => a.protects (M.color j) hy (ho b) (M.u j)

/-- The formula exists even for arbitrary finite lists of earlier tests.
Only the universal transfer argument will use the shape bound. -/
theorem expressed (i : Index) (hs : List Index) :
    Cert50.Expressed D f i (fun y =>
      (Scheme50.actual D f ivK S ps φ).Move (Natural.value K) i y hs) := by
  let C := Cut51.params D f i
  have input := input_tuple C P.N.vs.length
  refine Def.expressed (C:=C) D f i ?_ (fun _ e => e)
  refine Def.congr (vecEx (p:=fun x : Point K P.N.vs.length =>
    body D f ivK S ps φ i hs x.val) ?_) (fun x => (move_iff D f ivK S ps φ i hs x.val).symm)
  intro Y G g r read w hw
  exact body_def D f ivK S ps φ i hs (y:=fun x => (g x).val) (w:=w)
    ⟨fun x => (g x).property,fun j => (input.2 j).reindex g r read⟩ hw

theorem local_move : Scheme50.Local D f ivK S ps φ :=
  fun i hs _ _ => expressed D f ivK S ps φ i hs

end EH26.Frame.Transition51
