module

public import EH26.Profile50Projection

/-! Restrict all earlier rounds in physical order, including transport
through the composite embedding of the original field. -/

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

variable {K : Type} [Lean.Grind.Field K] [LT K] (j : Map F K)

def send (v : Tape F) : Tape K := fun d k => j.map (v d k)
def sendLog (v : LogEntry B F) : LogEntry B K := (v.1,send j v.2)

theorem mapped_snapshot (ps : List (LogEntry B F)) (a : LogEntry B F)
    (fs : List (LogEntry B F)) :
    snapshot (ps.map (sendLog j)) (sendLog j a) (fs.map (sendLog j)) =
      j.env (snapshot ps a fs) := by
  have hid (b : Tape F) : hide (send j b) = send j (hide b) := by
    funext d k
    cases d with
    | zero => exact (Review49.map_zero j).symm
    | succ => rfl
  let us := ps.map Prod.snd ++ a.2 :: fs.map (fun x => hide x.2)
  have eq : snapshot (ps.map (sendLog j)) (sendLog j a) (fs.map (sendLog j)) =
      read (us.map (send j)) := by
    simp [snapshot,us,sendLog,List.map_map,Function.comp_def,hid]
  rw [eq]
  change read _ = j.env (read us)
  funext d i k
  simp only [Trajectory.read,List.getElem?_map,Field.Embedding.env]
  cases us[i]? with
  | none => exact (Review49.map_zero j).symm
  | some => rfl

section
variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
    [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem mapped_coherent (iv : P.IVT F) (ik : P.IVT K) (D : Fragment)
    {xs : List (LogEntry A F)} (h : Coherent D s xs) :
    Coherent D s (xs.map (sendLog j)) := by
  induction s with
  | start => trivial
  | play s l ih =>
    obtain ⟨old,cur⟩ := h
    constructor
    · rw [List.map_map]
      have z := ih old
      rw [List.map_map] at z
      exact z
    intro ps a fs qs b gs x y t u m p r
    rw [← orient_map] at x y
    obtain ⟨xs,i,ys,x2,rfl,rfl,rfl⟩ := map_split x
    obtain ⟨zs,k,ws,y2,rfl,rfl,rfl⟩ := map_split y
    rw [mapped_snapshot,mapped_snapshot,
      j.holds_iff _ (P.library iv).laws (P.library ik).laws,
      j.holds_iff _ (P.library iv).laws (P.library ik).laws]
    apply cur _ _ _ _ _ _ x2 y2 (by simpa using t) (by simpa using u) _ p r
    simpa [Match,sendLog,Function.comp_def] using m

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
    [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem mapped_typed (a : Tape F) (h : Typed s a) : Typed s (send j a) := by
  induction s generalizing a with
  | start => exact fun d i => (congrArg j.map (h d i)).trans (Review49.map_zero j)
  | play s l ih =>
    exact ⟨ih _ h.1,fun k u => (congrArg j.map (h.2 k u)).trans (Review49.map_zero j)⟩
end

def restore (s : Schedule A) (x : Nat → F) : Tape F := fun d k =>
  if h : (d,k) ∈ cells s then x (List.getElem?_of_mem h).choose else 0

theorem restore_ok (s : Schedule A) (a : Tape F) (h : Typed s (tail a)) :
    restore s (fun i => j.map (flat s a i)) = send j (tail a) := by
  funext d k
  unfold restore
  split
  · rename_i m
    simp [flat,(List.getElem?_of_mem m).choose_spec,send,tail]
  · rename_i m
    exact ((congrArg j.map (unused _ _ h d k m)).trans (Review49.map_zero j)).symm

theorem involution (back : Bool) (x : Index) : direction back (direction back x) = x := by
  cases back
  · rfl
  exact rev_twice x

variable [DecidableEq B] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg} (D : Ready P)

def colors (_D : Ready P) := P.N.r.color ∘ direction l.back
def older (i : Index) := restore s (P.N.r.X (D.blocks.plan.visit (direction l.back i)))

theorem painted : Index.painted (colors D) := paint P.N.good.paint l.back

theorem previous (h : Profile (.play s l) T c v) :
    Profile s (fun _ _ => False) (l.prior ∘ colors D) (older D) := by
  obtain ⟨j,t,co,hx,_,_⟩ := Review49.Placed.source P
  let ix (i : Index) := direction l.back (copy t (D.blocks.plan.visit (direction l.back i)))
  have mono {i k : Index} (u : i < k) : ix i < ix k := by
    have ord {a b : Index} (e : a < b) :
        copy t (D.blocks.plan.visit a) < copy t (D.blocks.plan.visit b) :=
      (reflects _ _ _).mpr (D.blocks.plan.ordered _ _ e _ _)
    unfold ix
    cases l.back
    · exact ord u
    exact rev_lt _ _ (ord (rev_lt _ _ u))
  have col (i : Index) : colors D i = c (ix i) :=
    (D.blocks.plan.label _).symm.trans (co _)
  have eq (i : Index) : older D i = send j (tail (v (ix i))) := by
    unfold older
    rw [funext (hx _)]
    exact restore_ok j s _ (h.typed _).1
  refine ⟨fun i => by rw [eq]; exact mapped_typed j _ (h.typed _).1,fun _ _ _ m => False.elim m,?_⟩
  intro xs inc G
  have z := mapped_coherent j iv P.N.iv G (h.previous.coherent (xs.map ix)
    (List.pairwise_map.mpr (inc.imp mono)) G)
  rw [funext eq,funext col]
  simpa only [List.map_map,Function.comp_def,sendLog,logged] using! z

end EH26.Frame.Profile50
