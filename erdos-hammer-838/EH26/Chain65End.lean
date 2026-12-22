module

public import EH26.Chain65
public import EH26.Table65

/-! Build a linked chain with generated coefficients. To finish it, read
the local sign lists out of the flattened prescription and check only
the machine's local tests. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Chain65
open Std Lean.Grind Trajectory Cert50 Linear Pass62
open Cert64 (Chain Step unitStep)
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
open scoped Classical

def build : {L : Type} → Schedule L → List Step → Tests → Chain L
  | _, .start, _, T => .start T
  | _, .play s l, ps, T =>
    let p := ps.headD unitStep
    match p.body with
    | .inl a =>
      let c := Table65.pass s l a p T
      .answer (build s ps.tail (Boundary60.lower c.tests)) p c
    | .inr d =>
      let plan := d.plan l
      .fixed (build s ps.tail (Word53.lower plan.source)) p l plan (d.recipe l p) T

variable {A M : Type} (s : Schedule A)
theorem builds (ps : List Step) (T : Tests) :
    (build s ps T).schedule = s ∧ (build s ps T).tests = T ∧
    (build s ps T).linked ∧ Generated (build s ps T) := by
  induction s generalizing ps T with
  | start => exact ⟨rfl,rfl,trivial,trivial⟩
  | play s l ih =>
    simp only [build]
    split
    · rename_i a _
      obtain ⟨hs,ht,hl,g⟩ := ih ps.tail (Boundary60.lower (Table65.pass s l a (ps.headD unitStep) T).tests)
      exact ⟨congrArg (fun t => Schedule.play t l) hs,rfl,⟨hl,hs,ht⟩,g,_,Table65.generated _ _ _ _ _⟩
    · rename_i d _
      obtain ⟨hs,ht,hl,g⟩ := ih ps.tail (Word53.lower (d.plan l).source)
      exact ⟨congrArg (fun t => Schedule.play t l) hs,rfl,⟨hl,ht⟩,g⟩

theorem unflatten {X Y : Type} (f g : X → List Y) (xs : List X)
    (len : ∀ x, (f x).length = (g x).length)
    (eq : xs.flatMap f = xs.flatMap g) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons] at eq
    obtain ⟨a,b⟩ := List.append_inj eq (len x)
    exact List.forall_mem_cons.mpr ⟨a,ih b⟩

variable (U : Ultra Trials) {n : Nat} (T : Tests) (D : EndTest A)
    (P : Prescription A M) (signs : List A → List Field.Sign)
local notation "K" => Scalar U

/-- Tests are local, even though the boundary stores one concatenated list. -/
structure Last (n : Nat) : Prop where
  size : ∀ cs, (signs cs).length = (Lead52.termsAt T cs.length).length
  flatten : ∀ a, (P (word n a)).map Prod.fst = (parts (word n a)).flatMap signs
  valid : ∀ (cs : List A) (ts : List (Tape K)), cs.length = ts.length →
    (Lead52.termsAt T cs.length).map (fun t => sign (t.eval (ops K) (read ts))) = signs cs →
    ∀ p, D cs p → p.holds (ops K) (read ts)

variable [IntModule M] [LE M] [LT M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
theorem finish (ok : Last U T D P signs n)
    (h : Reach U n s T (exactMarks n P)) : Ends (G:=M) U s D n := by
  refine ⟨T,_,h,?_⟩
  rintro a ms hm r v ⟨_,colors,_,eq,_⟩
  change ms = _ at hm
  subst ms
  have col : word n a = (sites n).map (r ∘ ix) := by
    have e : (sites n).map (r ∘ ix) = (sites n).map (a ∘ ix) :=
      List.map_congr_left colors
    rw [e,← List.map_map,positions]; rfl
  rw [ok.flatten a,col,parts_map,List.flatMap_map,List.map_flatMap] at eq
  have each := unflatten _ _ _ (by
    intro xs
    simp only [Value55.actual,List.length_map,ok.size,Lead52.termsAt]) eq
  intro xs sub p mem
  rw [← positions n,List.map_map] at sub
  obtain ⟨us,hu,rfl⟩ := List.sublist_map_iff.mp sub
  rw [List.map_map] at mem ⊢
  apply ok.valid (us.map (r ∘ ix)) (us.map (v ∘ ix)) (by simp) _ p mem
  simpa only [Function.comp_apply,Value55.actual,List.map_map,List.length_map,
    Lead52.termsAt,Function.comp_def] using each us (parts_mem.mpr hu)

variable {u : Family} (a : OptionTable u) (c : Cert64.Cert)

variable (div : Divisible M) (fine : Fine U)

/-- The terminal sign table is read directly from the last recipe. -/
def finalSigns : {L : Type} → Chain L → List L → List Field.Sign
  | _, .start _, _ => []
  | _, .answer _ _ C, cs => (C.recipe.table cs).map Prod.fst
  | _, .fixed _ _ _ _ r _, cs => (r.table cs).map Prod.fst

theorem next_signs (r : Recipe A) (e : List A → Entries M) (x : Nat → A) :
    (next div n r e (word n x)).map Prod.fst =
      (parts (word n x)).flatMap fun cs => (r.table cs).map Prod.fst := by
  let bs := word n x
  let b := e bs
  let pairs := bs.zip ((sites n).map b.site)
  have pr : pairs.map Prod.fst = bs := List.map_fst_zip (by simp [bs,word])
  have ps : parts bs = (parts pairs).map (List.map Prod.fst) := by
    rw [← parts_map,pr]
  change ((parts pairs).flatMap (r.fill div b.common)).map Prod.fst =
    (parts bs).flatMap _
  rw [ps,List.flatMap_map,List.map_flatMap]
  simp only [Recipe.fill,List.map_map,Function.comp_def]

theorem flatten {q : Chain A} (hn : 0 < n) (ok : Checks U hn div q P)
    (pos : 0 < Cert64.depth q.schedule) (x : Nat → A) :
    (P (word n x)).map Prod.fst = (parts (word n x)).flatMap (finalSigns q) := by
  cases ok with
  | start => contradiction
  | answer _ C e _ _ _ _ =>
    exact next_signs div C.recipe (fun bs => e (bs.map C.l.prior) bs) x
  | fixed _ _ _ r _ b _ _ _ => exact next_signs div r b x

end EH26.Frame.Chain65
