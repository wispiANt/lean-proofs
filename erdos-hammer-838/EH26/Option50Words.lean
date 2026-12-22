module

public import EH26.Option50Align

/-! Insert the alternative inside its own slot, keeping exactly the same
reverse blocks. The alignment matches every row by rank. -/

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

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

variable {V : Type} [Lean.Grind.Field V] [LT V] [LE V] [LawfulOrderLT V]
  [IsLinearOrder V] [Lean.Grind.OrderedRing V]

open scoped Classical

variable (D : Ready P)
def altered (i : Index) (b : B) (t : Index) :=
  D.blocks.plan.alt t (if t = i then b else P.N.r.color t)

def expanded (L R xs : List Index) (a : Index → Index) :=
  Profile50.past D L xs ++ (xs.map a ++ R)

theorem left {L R : List Index} (k : Profile50.Legal D L R) (xs : List Index)
    {x : Index} (hx : x ∈ Profile50.past D L xs) : x < D.blocks.plan.active.a := by
  apply Lean.Grind.Preorder.lt_trans _ D.blocks.plan.ba
  rcases List.mem_append.mp hx with h|h
  · rcases List.mem_append.mp h with h|h
    · exact Lean.Grind.Preorder.lt_trans (k.2.2.1 _ h) D.blocks.plan.reserve.lt
    obtain ⟨t,_,m⟩ := (Profile50.blocks_mem D _ _).mp h
    exact ((D.blocks.plan.reserved _).incl
      (D.blocks.here _ _ ((Profile50.chunk_mem D _ _).mp m))).2
  exact ((D.blocks.plan.reserved _).incl
    (D.blocks.here _ _ ((Profile50.chunk_mem D _ _).mp h))).2

theorem expanded_order {L R xs : List Index} (k : Profile50.Legal D L R) (x : Increasing xs)
    (i : Index) (b : B) : Increasing (expanded D L R xs (altered D i b)) := by
  have inc := List.pairwise_append.mp (Profile50.ordered_word D k x)
  have on (t : Index) (m : t ∈ xs.map (altered D i b)) : D.blocks.plan.active.In t := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact (D.blocks.plan.localSlot u).incl (D.blocks.plan.choice u _).1
  refine List.pairwise_append.mpr ⟨inc.1,List.pairwise_append.mpr
    ⟨List.pairwise_map.mpr (x.imp (fun h => D.blocks.plan.ordered _ _ h _ _)),k.2.1,
      fun t m z n => Lean.Grind.Preorder.lt_trans (D.blocks.plan.aIn.incl (on _ m)).2 (k.2.2.2 _ n)⟩,?_⟩
  intro t m z n
  rcases List.mem_append.mp n with n|n
  · exact Lean.Grind.Preorder.lt_trans (left D k xs m) (on _ n).1
  exact inc.2.2 t m z (List.mem_append_right _ n)

theorem split_altered {ps fs : List Index} {i : Index} (b : B)
    (x : Increasing (ps ++ i::fs)) :
    (ps ++ i::fs).map (altered D i b) =
      ps.map D.blocks.plan.visit ++ D.blocks.plan.alt i b :: fs.map D.blocks.plan.visit := by
  obtain ⟨_,q,t⟩ := List.pairwise_append.mp x
  rw [List.map_append,List.map_cons]
  congr 1
  · apply List.map_congr_left
    intro z m
    rw [altered,if_neg (Lean.Grind.Preorder.ne_of_lt (t z m i (.head _)))]
    rfl
  rw [List.cons.injEq]
  refine ⟨by simp [altered],List.map_congr_left fun z m => ?_⟩
  rw [altered,if_neg (ne_of_gt ((List.pairwise_cons.mp q).1 z m))]
  rfl

theorem expanded_eq {ps fs qs gs L R : List Index} {i j : Index}
    (x : Increasing (ps ++ i::fs)) (p : ps.map P.N.r.color = qs.map P.N.r.color)
    (q : fs.map P.N.r.color = gs.map P.N.r.color) :
    (expanded D L R (ps ++ i::fs) (altered D i (P.N.r.color j))).map P.N.r.color =
      (expanded D L R (qs ++ j::gs) D.blocks.plan.visit).map P.N.r.color := by
  have len : (ps ++ i::fs).length = (qs ++ j::gs).length := by
    have u : ps.length = qs.length := by simpa using congrArg List.length p
    have v : fs.length = gs.length := by simpa using congrArg List.length q
    simp [u,v]
  have e : P.N.r.color ∘ D.blocks.plan.visit = P.N.r.color := funext D.blocks.plan.label
  unfold expanded
  rw [split_altered D _ x]
  simp only [List.map_append,List.map_cons,List.map_map,e,Profile50.past,
    Profile50.blocks_color D len,(D.blocks.plan.choice _ _).2,D.blocks.plan.label,p,q]

theorem past_zip {L R xs ys : List Index} {u v : Index → Index} (len : xs.length = ys.length) :
    (expanded D L R xs u).zip (expanded D L R ys v) =
    (Profile50.past D L xs).zip (Profile50.past D L ys) ++
    ((xs.map u).zip (ys.map v) ++ R.zip R) := by
  have lp : (Profile50.blocks D xs).length = (Profile50.blocks D ys).length := by
    simpa using congrArg List.length (Profile50.blocks_color D len)
  rw [expanded,expanded,List.zip_append (by simp [Profile50.past,lp]),
    List.zip_append (by simp [len])]

end EH26.Frame.Option50
