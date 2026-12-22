module

public import EH26.Option50Shift
public import EH26.Profile50Projection

/-! Project at the moving position while keeping all completed
rows to the left and all older rows to the right. Pooling supports
proves elementarity even for accidental equalities of entries. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Option50
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

open scoped Classical
open Profile50

def earlier (W : Window) (ys : List Index) := ys.filter (fun x => decide (x ≤ W.a))
def later (W : Window) (ys : List Index) := ys.filter (fun x => decide (W.b ≤ x))

theorem surround {W : Window} {ys : List Index} (inc : Increasing ys) {x : Index}
    (m : W.In x) : Increasing (earlier W ys ++ x :: later W ys) := by
  have l (i : Index) (h : i ∈ earlier W ys) : i < x :=
    Std.lt_of_le_of_lt (of_decide_eq_true (List.mem_filter.mp h).2) m.1
  have r (i : Index) (h : i ∈ later W ys) : x < i :=
    Std.lt_of_lt_of_le m.2 (of_decide_eq_true (List.mem_filter.mp h).2)
  refine List.pairwise_append.mpr ⟨inc.sublist List.filter_sublist,
    List.pairwise_cons.mpr ⟨r,inc.sublist List.filter_sublist⟩,?_⟩
  intro i hi j hj
  rcases List.mem_cons.mp hj with rfl|k
  · exact l i hi
  exact Lean.Grind.Preorder.lt_trans (l i hi) (r j k)

def present (D : Ready P) (i : Index) (b : B) (ys : List Index) :=
  let ps := earlier (D.blocks.plan.slot i) ys
  let fs := later (D.blocks.plan.slot i) ys
  Visible P.N.r (ps.zip ps ++ [(D.blocks.plan.alt i b,D.blocks.plan.visit i)]) (fs.zip fs)

def graph (D : Ready P) (i : Index) (b : B) (x y : P.N.F) :=
  ∃ xs : List Index, ∀ ys, xs ⊆ ys → present D i b ys x y

theorem elementary (D : Ready P) (h : Profile (.play s l) T c v)
    (i : Index) (b : B) (ok : l.prior b = l.prior (P.N.r.color i)) :
    Elementary (graph D i b) := by
  intro xs rel e f valid
  obtain ⟨ys,inc,_,all⟩ := pool xs (fun _ => True)
    (fun z ys => graph D i b z.1 z.2 → present D i b ys z.1 z.2) (by
      intro z
      by_cases p : graph D i b z.1 z.2
      · obtain ⟨w,t⟩ := p
        exact ⟨w,by simp,fun ys u _ => t ys u⟩
      exact ⟨[],by simp,fun _ _ q => False.elim (p q)⟩)
  apply project h P _ _ _ _ _ _ (surround inc (D.blocks.plan.choice i b).1)
    (surround inc (D.blocks.plan.room i)) rfl
    (by rw [(D.blocks.plan.choice i b).2,D.blocks.plan.label]; exact ok) rfl
  intro d n k
  rw [List.zip_append rfl]
  rcases valid d n k with ⟨a,u⟩|m
  · rw [a,u]; exact .zero
  exact all _ m (rel _ m)

theorem realize (D : Ready P) (h : Profile (.play s l) T c v) :
    ∃ U : Ultra (Diagrams P.N.F), EH26.Sweep.Scalar.Field.Uni.P.IVT (U.Power P.N.F) ∧
      ∀ i b, l.prior b = l.prior (P.N.r.color i) →
        ∃ φ, Shift D i b (diagonal U) φ := by
  obtain ⟨U,all⟩ := common P.N.F
  refine ⟨U,U.ivt P.N.iv,fun i b ok => ?_⟩
  by_cases eq : b = P.N.r.color i
  · subst b
    exact ⟨diagonal U,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,
      fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨φ,m⟩ := all _ (elementary D h i b ok)
  refine ⟨φ,fun a k => m _ _ ⟨[],fun _ _ => .base _ _⟩,
    fun x g k => m _ _ ⟨[x],fun ys sub => ?_⟩,
    fun x g k => m _ _ ⟨[x],fun ys sub => ?_⟩,
    fun k => m _ _ ⟨[],fun _ _ => .X (List.mem_append_left _
      (List.mem_append_right _ (.head _))) k⟩,
    fun k => m _ _ ⟨[],fun _ _ => .Z (List.mem_append_right _ (.head _)) k⟩,
    fun t => False.elim (eq t)⟩
  · rcases g with g|g
    · exact .X (List.mem_append_left _ (List.mem_append_left _ (Profile50.diag
        (List.mem_filter.mpr ⟨sub (.head _),decide_eq_true g⟩)))) k
    exact .X (List.mem_append_right _ (Profile50.diag
      (List.mem_filter.mpr ⟨sub (.head _),decide_eq_true g⟩))) k
  exact .Z (List.mem_append_left _ (Profile50.diag
    (List.mem_filter.mpr ⟨sub (.head _),decide_eq_true g⟩))) k

end EH26.Frame.Option50
