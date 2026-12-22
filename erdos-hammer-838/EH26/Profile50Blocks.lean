module

public import EH26.Profile50Old

/-! A simultaneous comparison uses the same template inside every
reserve block. Read the blocks backwards, then the initial block, then
the selected visits forwards, then the fixed right X supports. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Profile50
open Std Trajectory Gap45 Min47 Cells Place49 Sweep49 Cell48
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open EH25.SweepOnline (orient orient_map)
open Lean.Grind.Preorder (lt_trans)
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] {s : Schedule A}
  {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}

def tidy (xs : List Index) : List Index :=
  (sorted xs).choose.filter (fun i => decide (i ∈ xs))

theorem tidy_inc (xs : List Index) : Increasing (tidy xs) :=
  (sorted xs).choose_spec.1.sublist List.filter_sublist

theorem tidy_mem {i : Index} {xs : List Index} : i ∈ tidy xs ↔ i ∈ xs :=
  ⟨fun m => of_decide_eq_true (List.mem_filter.mp m).2,fun m =>
    List.mem_filter.mpr ⟨(sorted xs).choose_spec.2 m,decide_eq_true m⟩⟩

variable [DecidableEq B] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg} (D : Ready P)

def template := tidy (positions D.blocks.template)
def chunk (i : Option Index) := (template D).map (D.blocks.rename i).toFun

theorem chunk_inc (i : Option Index) : Increasing (chunk D i) :=
  List.pairwise_map.mpr ((tidy_inc _).imp (fun h => ((D.blocks.rename i).order _ _).mpr h))

theorem chunk_mem (i : Option Index) (x : Index) :
    x ∈ chunk D i ↔ x ∈ positions (D.blocks.support i) := by
  simp only [chunk,template,Arrangement.support,image,positions,← List.map_append,
    List.mem_map,tidy_mem]

theorem chunk_color (i : Option Index) :
    (chunk D i).map P.N.r.color = (template D).map P.N.r.color := by
  rw [chunk,List.map_map]
  exact List.map_congr_left fun _ _ => (D.blocks.rename i).paint _

def blocks : List Index → List Index
  | [] => []
  | i::is => blocks is ++ chunk D (some i)

theorem blocks_mem (is : List Index) (x : Index) :
    x ∈ blocks D is ↔ ∃ i ∈ is, x ∈ chunk D (some i) := by
  induction is with
  | nil => simp [blocks]
  | cons i is ih => simp [blocks,ih,or_comm]

theorem blocks_inc {is : List Index} (h : Increasing is) : Increasing (blocks D is) := by
  induction is with
  | nil => simp [Increasing,blocks]
  | cons i is ih =>
    obtain ⟨ord,tail⟩ := List.pairwise_cons.mp h
    refine List.pairwise_append.mpr ⟨ih tail,chunk_inc D _,?_⟩
    intro x m y n
    obtain ⟨j,m,hj⟩ := (blocks_mem D _ _).mp m
    exact Lean.Grind.Preorder.lt_trans (D.blocks.here _ x ((chunk_mem D _ x).mp hj)).2
      (Lean.Grind.Preorder.lt_trans (D.blocks.plan.backwards _ _ (ord j m))
      (D.blocks.here _ y ((chunk_mem D _ y).mp n)).1)

theorem blocks_color {is js : List Index} (len : is.length = js.length) :
    (blocks D is).map P.N.r.color = (blocks D js).map P.N.r.color := by
  induction is generalizing js with
  | nil => rw [List.length_eq_zero_iff.mp len.symm]
  | cons i is ih =>
    cases js with
    | nil => simp at len
    | cons j js =>
      simp only [blocks,List.map_append,chunk_color,ih (show is.length = js.length from Nat.succ.inj len)]

theorem blocks_zip {is js : List Index} (len : is.length = js.length)
    {i j t : Index} (m : (i,j) ∈ is.zip js) (ht : t ∈ template D) :
    ((D.blocks.rename (some i)).toFun t,(D.blocks.rename (some j)).toFun t) ∈
      (blocks D is).zip (blocks D js) := by
  induction is generalizing js with
  | nil => simp at m
  | cons a is ih =>
    cases js with
    | nil => simp at m
    | cons b js =>
      have l : is.length = js.length := Nat.succ.inj len
      have e : (blocks D is).length = (blocks D js).length := by
        simpa using congrArg List.length (blocks_color D l)
      rw [blocks,blocks,List.zip_append e]
      rcases List.mem_cons.mp m with u|u
      · cases u
        exact List.mem_append_right _ (zipMap _ _ (diag ht))
      exact List.mem_append_left _ (ih l u)

def past (L is : List Index) := (L ++ blocks D is) ++ chunk D none

def Legal (L R : List Index) : Prop :=
  Increasing L ∧ Increasing R ∧ (∀ i ∈ L, i < D.blocks.plan.reserve.a) ∧
    ∀ i ∈ R, D.V.J.b < i

theorem ordered_word {L R : List Index} (k : Legal D L R) {is : List Index} (h : Increasing is) :
    Increasing (past D L is ++ (is.map D.blocks.plan.visit ++ R)) := by
  let A := D.blocks
  have inb (x : Index) (m : x ∈ blocks D is) : A.plan.reserve.In x := by
    obtain ⟨j,_,n⟩ := (blocks_mem D _ _).mp m
    exact (A.plan.reserved _).incl (A.here _ _ ((chunk_mem D _ x).mp n))
  have mid : Increasing (blocks D is ++ chunk D none) := by
    refine List.pairwise_append.mpr ⟨blocks_inc D h,chunk_inc D _,?_⟩
    intro x m y n
    obtain ⟨j,_,u⟩ := (blocks_mem D _ _).mp m
    exact Lean.Grind.Preorder.lt_trans (A.here _ x ((chunk_mem D _ _).mp u)).2
      (Lean.Grind.Preorder.lt_trans (A.plan.initial _) (A.here _ y ((chunk_mem D _ _).mp n)).1)
  have ib (x : Index) (m : x ∈ blocks D is ++ chunk D none) : A.plan.reserve.In x :=
    (List.mem_append.mp m).elim (inb x) (fun n =>
      (A.plan.reserved _).incl (A.here _ _ ((chunk_mem D _ x).mp n)))
  have p : Increasing (past D L is) := by
    rw [past,List.append_assoc]
    exact List.pairwise_append.mpr ⟨k.1,mid,fun x m y n => Lean.Grind.Preorder.lt_trans (k.2.2.1 x m) (ib y n).1⟩
  have q (x : Index) (m : x ∈ is.map A.plan.visit) : A.plan.active.In x := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact (A.plan.localSlot i).incl (A.plan.room i)
  have r : Increasing (is.map A.plan.visit ++ R) :=
    List.pairwise_append.mpr ⟨List.pairwise_map.mpr (h.imp fun u => A.plan.ordered _ _ u _ _),
      k.2.1,fun x m y n => Lean.Grind.Preorder.lt_trans (A.plan.aIn.incl (q x m)).2 (k.2.2.2 y n)⟩
  refine List.pairwise_append.mpr ⟨p,r,?_⟩
  intro x m y n
  have t : x < A.plan.reserve.b := by
    rw [past,List.append_assoc] at m
    exact (List.mem_append.mp m).elim (fun e => Lean.Grind.Preorder.lt_trans (k.2.2.1 _ e) A.plan.reserve.lt)
      (fun e => (ib x e).2)
  apply Lean.Grind.Preorder.lt_trans (Lean.Grind.Preorder.lt_trans t A.plan.ba)
  rcases List.mem_append.mp n with n|n
  · exact (q y n).1
  exact Lean.Grind.Preorder.lt_trans A.plan.active.lt
    (Lean.Grind.Preorder.lt_trans A.plan.aIn.2 (k.2.2.2 y n))

end EH26.Frame.Profile50
