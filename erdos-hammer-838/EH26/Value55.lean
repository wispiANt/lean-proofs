module

public import EH26.Rank54

/-! Interpret the unchanged Word53 and Rank54 report tests
with an arbitrary convex valuation satisfying the elimination laws.
This covers the coordinatewise valuation of FrameModel. The natural
valuation on the second power need not agree with this valuation. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Value55
open Std Lean.Grind Linear Trajectory Cert50 Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Valued.Indexed hiding Index Source
open Word53
open scoped Classical

variable {F G C : Type} [Lean.Grind.Field F] [LT F] [IntModule G]

def data (xs : List Index) (v : Index → Tape F) (a : Entries G) :
    Unit → List (Fin xs.length) → State F G :=
  fun _ is => (read ((is.map xs.get).map v),
    coordinate (a.common ++ (is.map xs.get).flatMap a.site))

section
variable (xs : List Index) (v : Index → Tape F) (b : Entries G)

theorem projected (a : Indexed.Key Unit) (is js : List (Fin xs.length)) (sub : is ⊆ js) :
    Subst.Realizes (project a (is.map js.idxOf)) (read ((js.map xs.get).map v))
      (world (data xs v b) a is).1 := by
  induction a generalizing is with
  | base =>
    intro d i j
    simp only [Word53.project,world,data,Trajectory.read,List.getElem?_map]
    cases z : is[i]? with
    | none => exact Subst.zero
    | some x =>
      have e := lookup (sub (List.mem_of_getElem? z))
      simp only [Option.map_some,Term.eval,Trajectory.read,List.getElem?_map]
      rw [e]; rfl
  | pair k l r ih jh =>
    intro d i j
    simp only [Word53.project,world,Indexed.zip,← List.map_take,← List.map_drop]
    split
    · exact ih _ (List.Subset.trans (List.take_sublist ..).subset sub) _ _ _
    · exact jh _ (List.Subset.trans (List.drop_sublist ..).subset sub) _ _ _

theorem specialize_ok (a : Indexed.Key Unit) (is : List (Fin xs.length)) (p : Term) :
    (specialize a is p).eval (ops F) (read (((cover is).map xs.get).map v)) =
      p.eval (ops F) (world (data xs v b) a is).1 :=
  Subst.eval (projected xs v b a is _ (cover_ok is).2.2) p


end

variable [LE F] [LE G]
variable (ν : Valuation F G)

def actual (T : Tests) (v : Index → Tape F) (xs : List Index) : Marks G :=
  (T.filter (fun p => p.1 == xs.length)).map fun p =>
    let x := p.2.eval (ops F) (read (xs.map v))
    (sign x,Valued.value ν x)

def selected (T : Tests) (c : Index → C) (v : Index → Tape F)
    (a : Entries G) (xs : List Index) : Slate C G :=
  ⟨a.common,xs.map (fun i => (c i,a.site i)),(parts xs).flatMap (actual ν T v)⟩

section
variable [LT G]
def holds (p : Source C) (c : Index → C) (v : Index → Tape F) (a : Entries G)
    (xs : List Index) :=
  ∀ i : Fin xs.length, p.holds ν (world (data xs v a))
    (fun g is => g (is.map (c ∘ xs.get))) (fun _ => i)

def rankHolds (p : Rank54.Program C) (c : Index → C) (v : Index → Tape F) (a : Entries G)
    (xs : List Index) :=
  ∀ i : Fin xs.length, p.holds ν (world (data xs v a))
    (Rank54.guards (c ∘ xs.get)) (fun _ => i)

end

def mark (ν : Valuation F G) (xs : List Index) (v : Index → Tape F) (l : Label xs.length) :=
  let x := l.2.eval (ops F) (read ((l.1.map xs.get).map v))
  (sign x,Valued.value ν x)

variable (T : Tests) (c : Index → C) (v : Index → Tape F) (b : Entries G)
  (xs : List Index)

theorem all_marks :
    (selected ν T c v b xs).tests = (labels T xs.length).map (mark ν xs v) := by
  have e : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem <;> simp
  change (parts xs).flatMap (actual ν T v) = _
  conv => lhs; arg 2; rw [← e,parts_map]
  simp only [List.flatMap_map,Word53.labels,List.map_flatMap,List.map_map,Function.comp_def,
    actual,List.length_map,mark]

variable [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LT G]

attribute [local instance] Word53.instDecidableEqTerm

theorem address_ok (l : Label xs.length) (h : l ∈ labels T xs.length) :
    deref (selected ν T c v b xs).vector (address T (selected ν T c v b xs).report l) = mark ν xs v l := by
  let w := selected ν T c v b xs
  have k : ∀ a ∈ w.tests, a.1 = .zero → a.2 = 0 := by
    rw [show w.tests = _ from all_marks ν T c v b xs]
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    simp only [mark,Valued.sign_zero,Valued.value]
    intro z;rw [if_pos z]
  have q : (offsets 0 w.report.signs).map (deref w.vector) = (labels T xs.length).map (mark ν xs v) := by
    rw [← all_marks ν T c v b xs]
    simpa only [List.length_nil,List.nil_append,Slate.vector,List.append_assoc] using!
      offsets_ok [] (w.common ++ w.sites.flatMap Prod.snd) w.tests k
  have t := congrArg (fun u => u[@List.idxOf _ instBEqOfDecidableEq l (labels T xs.length)]?) q
  simp only [List.getElem?_map,lookup h,Option.map_some] at t
  unfold address
  change deref w.vector (((offsets 0 w.report.signs)[@List.idxOf _ instBEqOfDecidableEq l (labels T xs.length)]?).getD (.zero,none)) = _
  cases z : (offsets 0 w.report.signs)[@List.idxOf _ instBEqOfDecidableEq l (labels T xs.length)]? <;> rw [z] at t
  · contradiction
  · exact Option.some.inj t

local notation "sl" => selected ν T c v b xs
local notation "W" => world (data xs v b)

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem env_ok (a : Indexed.Key Unit) (is : List (Fin xs.length)) (j : Nat) :
    fetch (sl).vector (env (sl).report a is j) = (W a is).2 j := by
  induction a generalizing is j with
  | base =>
    have k (i : Fin xs.length) : (segmentAt (sl).report (i.val+1)).map (fetch (sl).vector) =
        b.site (xs.get i) := by
      rw [segment_ok]
      simp [selected]
    have m : (segmentAt (sl).report 0 ++ is.flatMap (fun i => segmentAt (sl).report (i.val+1))).map
        (fetch (sl).vector) = b.common ++ (is.map xs.get).flatMap b.site := by
      simp only [List.map_append,List.map_flatMap,List.flatMap_map,k]
      rw [segment_ok]
      rfl
    simp only [env,world,data,coordinate,← m,List.getElem?_map]
    cases (segmentAt (sl).report 0 ++ is.flatMap (fun i => segmentAt (sl).report (i.val+1)))[j]? <;> rfl
  | pair k l r ih jh =>
    simp only [env,world,Indexed.zip]
    split
    · exact ih _ _
    · exact jh _ _

theorem correct (a : Indexed.Key Unit) (m : Nat) (t : Code)
    (sub : testsFor a m t ⊆ T) :
    Correct ν W (table T (sl).report) a m t := by
  intro is len
  subst m
  let u := fun p => address T (sl).report (cover is,specialize a is p)
  let state := W a is
  have ok (p) (h : p ∈ t.observations) :
      deref (sl).vector (u p) = (Menu.signs state.1 p,
        Valued.value ν (p.eval (ops F) state.1)) := by
    have z : (cover is,specialize a is p) ∈ labels T xs.length :=
      List.mem_flatMap.mpr ⟨_,(cover_ok is).1,List.mem_map.mpr
        ⟨_,List.mem_filter.mpr ⟨sub (specialize_mem a is h),beq_self_eq_true _⟩,rfl⟩⟩
    have k := address_ok ν T c v b xs _ z
    simp only [mark,specialize_ok xs v b] at k
    exact k
  refine ⟨fun p h => (congrArg Prod.fst (ok p h)).symm,?_⟩
  intro row _
  have z : (t.observations.map fun p => (u p).2).map (fetch (sl).vector) =
      obs ν state.1 t.observations := by
    rw [List.map_map]
    exact List.map_congr_left fun p h => congrArg Prod.snd (ok p h)
  let is' := t.observations.map (fun p => (u p).2) ++ targets (env (sl).report a is) 0 row.length
  change _ ↔ decide ((sl).report.linear (combine is' row)) = true
  rw [decide_eq_true_eq]
  change _ ↔ dot (combine is' row) (sl).vector < 0
  unfold is'
  rw [combined,List.map_append,z,targets_ok _ _ _ (env_ok ν T c v b xs a is)]

theorem tables_ok {D : Type} {p : Indexed.Index Unit (List D → Prop) Code}
    (h : gather p ⊆ T) : Uses (Correct ν W (table T (sl).report)) p := by
  induction p with
  | literal | guard => trivial
  | atom => exact correct ν T c v b xs _ _ _ h
  | neg _ ih | block _ _ ih => exact ih h
  | both p q ih jh => exact ⟨ih (fun _ m => h (List.mem_append_left _ m)),
      jh (fun _ m => h (List.mem_append_right _ m))⟩

variable [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

theorem word_iff (law : Laws ν) (p : Source C)
    (c : Index → C) (v : Index → Tape F) (b : Entries G) (xs : List Index) :
    word p (selected ν (Word53.lower p) c v b xs).report ↔ holds ν p c v b xs := by
  let r := (selected ν (Word53.lower p) c v b xs).report
  have e : xs.length = r.colors.length := by simp [r,selected,Slate.report]
  have k : r.colors.get ∘ Fin.cast e = c ∘ xs.get := by
    funext i
    simp [r,selected,Slate.report]
    rfl
  rw [run_iff p r e,run,k]
  exact forall_congr' fun i => Indexed.Source.compile_iff _ law _ _ _
    (List.finRange xs.length) listed _ () p (tables_ok ν (Word53.lower p) c v b xs (List.Subset.refl _))

theorem rank_iff (law : Laws ν) (p : Rank54.Program C) (sub : Word53.lower p ⊆ T) :
    Rank54.word T p (selected ν T c v b xs).report ↔ rankHolds ν p c v b xs := by
  let r := (selected ν T c v b xs).report
  have e : xs.length = r.colors.length := by simp [r,selected,Slate.report]
  have k : r.colors.get ∘ Fin.cast e = c ∘ xs.get := by
    funext i
    simp [r,selected,Slate.report]
    rfl
  rw [Rank54.cast_run T p r _ e,Rank54.run,k]
  exact forall_congr' fun i => Indexed.Source.compile_iff _ law _ _ _
    (List.finRange xs.length) listed _ () p (tables_ok ν T c v b xs sub)

end EH26.Frame.Value55
