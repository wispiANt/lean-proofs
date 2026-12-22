module

public import EH26.Fixed67Decode

@[expose] public section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Fixed67
open Std Trajectory Linear Cert50 Cell48 Place49 Syntax60 Pass62
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Valued.Indexed hiding Index Source
variable {A B M : Type} (C : Cert A B) (U : Ultra Trials)
local notation "K" => Scalar U
local notation "G" => Gamma U
local notation "V" => valuation U
variable [Lean.Grind.IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [Lean.Grind.OrderedAdd M] (paint : Index → B) (b : Entries M)
  (ms : Marks M) {n : Nat}

structure Template (n : Nat) : Prop where
  shared : b.common.length = C.recipe.oldCommon + C.size
  width : ∀ x ∈ sites n, (b.site x).length = Fill62.block C
  races : ∀ us, us.Sublist (sites n) → C.check (Value55.template paint us b []).report

theorem transfer (ok : Template C paint b n) (a : Entries G) (marks : Marks G)
    (same : (Value55.template paint (sites n) a marks).report =
      (Value55.template paint (sites n) b ms).report) :
    Template C paint a n := by
  simp only [Value55.template,Slate.report,List.map_map,Function.comp_def,List.flatMap_map,
    Report.mk.injEq,List.cons.injEq,true_and] at same
  obtain ⟨sig,⟨lc,ls⟩,lin⟩ := same
  have lt : (Cert50.nonzero marks).length = (Cert50.nonzero ms).length := by
    rw [← Word53.count_ok,← Word53.count_ok,sig]
  have lsite (i : Index) (hi : i ∈ sites n) : (a.site i).length = (b.site i).length :=
    List.map_inj_left.mp ls i hi
  have len : ((sites n).flatMap a.site).length = ((sites n).flatMap b.site).length := by
    simp only [List.length_flatMap,ls]
  let L := Cert50.nonzero marks ++ a.common ++ (sites n).flatMap a.site
  let R := Cert50.nonzero ms ++ b.common ++ (sites n).flatMap b.site
  have first : (Cert50.nonzero marks ++ a.common).length =
      (Cert50.nonzero ms ++ b.common).length := by simp [lc,lt]
  have comm : Project L R a.common b.common :=
    (Project.head first).trans (Project.tail lt lc)
  have loc : Project L R ((sites n).flatMap a.site) ((sites n).flatMap b.site) :=
    Project.tail first len
  refine ⟨lc.trans ok.shared,fun x h => (lsite x h).trans (ok.width x h),?_⟩
  intro us sub cs colors line mem race hr
  have pr := comm.append (Project.collect us a.site b.site fun i hi =>
    Project.pick (sites n) _ _ lsite loc i (sub.subset hi))
  have tc := ok.races us sub cs (by
    simpa [Value55.template,Slate.report,Function.comp_def] using colors) line mem race hr
  rw [Dominance53.check_iff] at tc ⊢
  simp only [Value55.template,List.flatMap_map] at tc ⊢
  exact fun row m => (Linear.comparison (pr.same lin) row race.top).mpr (tc row m)

theorem restores (table : Fill62.Table C)
    (names : ∀ cs, C.names cs = Lead52.termsAt C.priorTests cs.length)
    (hs : safe C = true) (ok : Template C paint b n) :
    Restores U C.l (plan C) C.recipe C.priorTests (n:=n) paint b ms (siteTest C) := by
  intro v a rep y len
  have valid := transfer C U paint b ms ok a
    ((parts (sites n)).flatMap (Value55.actual V (Word53.lower (plan C).source) (v ∘ ix))) rep
  change y.length = C.m at len
  let t : Fin C.m → K := fun i => y.get (i.cast len.symm)
  have yt : List.ofFn t = y := by apply List.ext_getElem <;> simp [t,len]
  rw [← yt]
  intro w shared z us sub sitesOK
  have h : (common C).holds V (binders (Trajectory.read []) (List.ofFn t)) (Valued.coordinate a.common) := by
    simpa only [w,Forward56.bindWorld,world,Value55.data,List.map_nil,List.flatMap_nil,
      List.append_nil,Valued.eval,plan] using shared
  have localOK (x : Index) (m : x ∈ us) :
      (siteTest C (paint x)).holds V (env C U t (v (ix x)) (z x))
        (Valued.coordinate (a.common ++ a.site x)) := by
    obtain ⟨i,hi,r⟩ := sitesOK x m
    simpa only [w,Forward56.bindWorld,world,Value55.data,List.map_cons,List.map_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,hi,Function.comp_apply,
      Valued.eval,env] using r
  let cs := us.map paint
  have size : cs.length = us.length := List.length_map _
  let atX (i : Fin cs.length) := us.get (i.cast size)
  have hit (i : Fin cs.length) : us[i.val]? = some (atX i) := by
    simp [atX,show i.val < us.length from (i.cast size).isLt]
  have mem (i : Fin cs.length) := List.mem_of_getElem? (hit i)
  have color (i : Fin cs.length) : cs.get i = paint (atX i) := by simp [cs,atX]
  let u (i : Fin cs.length) := coords C U t (v (ix (atX i))) (z (atX i)) (cs.get i)
  let out (i : Fin cs.length) := tape C U (v (ix (atX i))) (z (atX i))
  have info (i : Fin cs.length) :=
    site_ok C U t (v (ix (atX i))) (z (atX i)) (cs.get i) a.common (a.site (atX i))
      valid.shared (valid.width _ (sub.subset (mem i))) (by rw [color]; exact localOK _ (mem i))
  have ans := decode C U t cs a.common valid.shared h table
    (Value55.template paint us a []) rfl
    (by simp [Value55.template,Slate.report,List.map_map,Function.comp_def,cs])
    (valid.races us sub) u (fun i => (info i).1)
    (fun i j => by
      simp only [Value55.template,List.flatMap_map]
      exact Terminal57.read_block a.site (Fill62.block C) us
        (fun x hx => valid.width x (sub.subset hx)) (hit i) ((info i).2.1 j))
    out (fun i => typed U _ _) (by funext i j; exact (info i).2.2 j)
  let played := fun x => push (pad (z x)) (v (ix x))
  have out_eq : List.ofFn out = (us.map played).map (clip (.play C.s C.l)) := by
    apply List.ext_getElem <;> simp [out,atX,size,tape,played]
  rw [out_eq,names,size] at ans
  apply ans.trans
  simp only [Lead52.termsAt,List.map_map,Function.comp_def,Value55.actual]
  apply List.map_congr_left
  intro p hp
  have support := List.all_eq_true.mp hs p (List.mem_filter.mp hp).1
  have e := eval_clip U _ (us.map played) _ support
  simp only [List.map_map,Function.comp_def] at e
  rw [e]

end EH26.Frame.Fixed67
