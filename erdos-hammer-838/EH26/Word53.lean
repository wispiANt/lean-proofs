module

public import EH26.Word53Report

/-! Eliminate scalars on a finite word and express
the remaining tests entirely on the selected certificate report.
There is no uniformity hypothesis on the sizes of site records. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Word53
open Std Lean.Grind Linear Natural Trajectory Cert50 Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Valued.Indexed hiding Index Source
open scoped Classical
variable {F C : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

variable {n : Nat}

def segmentAt (r : Report C) (i : Nat) :=
  ((ranges (countNZ r.signs) r.sizes)[i]?).getD []

def env (r : Report C) : Indexed.Key Unit → List (Fin n) → Nat → Addr
  | .base _,is => fun j =>
    ((segmentAt r 0 ++ is.flatMap (fun i => segmentAt r (i.val+1)))[j]?).getD none
  | .pair k l u,is => Indexed.zip (env r l (is.take k)) (env r u (is.drop k))

theorem segment_ok {G : Type} [IntModule G] [LT G] (w : Slate C G) (i : Nat) :
    (segmentAt w.report i).map (fetch w.vector) =
      ((w.common :: w.sites.map Prod.snd)[i]?).getD [] := by
  have k := ranges_ok (Cert50.nonzero w.tests) (w.common :: w.sites.map Prod.snd)
  have e : (ranges (countNZ w.report.signs) w.report.sizes).map
      (List.map (fetch w.vector)) = w.common :: w.sites.map Prod.snd := by
    simpa only [Slate.vector,List.append_assoc,Slate.report,count_ok,List.map_cons,
      List.flatten_cons,List.map_map,Function.comp_def,List.flatMap_def] using k
  unfold segmentAt
  rw [← e,List.getElem?_map]
  cases (ranges (countNZ w.report.signs) w.report.sizes)[i]? <;> rfl

variable (T : Tests) (c : Index → C) (v : Index → Tape F) (b : Entries (Group F))
  (xs : List Index)

local notation "sl" => Cert50.selected T c v b xs
local notation "W" => world (data xs v b)

theorem env_ok (a : Indexed.Key Unit) (is : List (Fin xs.length)) (j : Nat) :
    fetch (sl).vector (env (sl).report a is j) = (W a is).2 j := by
  induction a generalizing is j with
  | base =>
    have k (i : Fin xs.length) : (segmentAt (sl).report (i.val+1)).map (fetch (sl).vector) =
        b.site (xs.get i) := by
      rw [segment_ok]
      simp [Cert50.selected]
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

def table (T : Tests) (r : Report C) : Tables Unit (Fin n) :=
  fun a is t =>
    let atTerm := fun p => address T r (cover is,specialize a is p)
    ⟨fun p => (atTerm p).1,fun row => decide (r.linear (combine
      (t.observations.map (fun p => (atTerm p).2) ++
        targets (env r a is) 0 row.length) row))⟩

theorem targets_ok {G : Type} [IntModule G] (w : List G) (u : Nat → Addr) (y : Nat → G)
    (h : ∀ j, fetch w (u j) = y j) (i m : Nat) :
    (targets u i m).map (fetch w) = targets y i m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [targets,targets,List.map_cons,h,ih]

theorem correct (a : Indexed.Key Unit) (m : Nat) (t : Code)
    (sub : testsFor a m t ⊆ T) :
    Correct (Natural.value F) W (table T (sl).report) a m t := by
  intro is len
  subst m
  let u := fun p => address T (sl).report (cover is,specialize a is p)
  let state := W a is
  have ok (p) (h : p ∈ t.observations) :
      deref (sl).vector (u p) = (Menu.signs state.1 p,
        Valued.value (Natural.value F) (p.eval (ops F) state.1)) := by
    have z : (cover is,specialize a is p) ∈ labels T xs.length :=
      List.mem_flatMap.mpr ⟨_,(cover_ok is).1,List.mem_map.mpr
        ⟨_,List.mem_filter.mpr ⟨sub (specialize_mem a is h),beq_self_eq_true _⟩,rfl⟩⟩
    have k := address_ok T c v b xs _ z
    simp only [mark,specialize_ok xs v b] at k
    exact k
  refine ⟨fun p h => (congrArg Prod.fst (ok p h)).symm,?_⟩
  intro row _
  have z : (t.observations.map fun p => (u p).2).map (fetch (sl).vector) =
      obs (Natural.value F) state.1 t.observations := by
    rw [List.map_map]
    exact List.map_congr_left fun p h => congrArg Prod.snd (ok p h)
  let is' := t.observations.map (fun p => (u p).2) ++ targets (env (sl).report a is) 0 row.length
  change _ ↔ decide ((sl).report.linear (combine is' row)) = true
  rw [decide_eq_true_eq]
  change _ ↔ dot (combine is' row) (sl).vector < 0
  unfold is'
  rw [combined,List.map_append,z,targets_ok _ _ _ (env_ok T c v b xs a is)]

theorem tables_ok {p : Indexed.Index Unit (List C → Prop) Code}
    (h : gather p ⊆ T) : Uses (Correct (Natural.value F) W (table T (sl).report)) p := by
  induction p with
  | literal | guard => trivial
  | atom => exact correct T c v b xs _ _ _ h
  | neg _ ih | block _ _ ih => exact ih h
  | both p q ih jh => exact ⟨ih (fun _ m => h (List.mem_append_left _ m)),
      jh (fun _ m => h (List.mem_append_right _ m))⟩

def run (p : Source C) (r : Report C) (n : Nat) (h : n = r.colors.length) :=
  ∀ i : Fin n, (p.compile ()).holds
    (fun g is => g (is.map (r.colors.get ∘ Fin.cast h)))
    (tests (table (lower p) r)) (fun _ => i)

def word (p : Source C) (r : Report C) := run p r _ rfl

theorem run_iff (p : Source C) (r : Report C) (h : n = r.colors.length) :
    word p r ↔ run p r n h := by subst n; rfl

theorem word_iff (law : Laws (Natural.value F)) (p : Source C)
    (c : Index → C) (v : Index → Tape F) (b : Entries (Group F)) (xs : List Index) :
    word p (Cert50.selected (lower p) c v b xs).report ↔ holds p c v b xs := by
  let r := (Cert50.selected (lower p) c v b xs).report
  have e : xs.length = r.colors.length := by simp [r,Cert50.selected,Slate.report]
  have k : r.colors.get ∘ Fin.cast e = c ∘ xs.get := by
    funext i
    simp [r,Cert50.selected,Slate.report]; rfl
  rw [run_iff p r e,run,k]
  exact forall_congr' fun i => Indexed.Source.compile_iff _ law _ _ _
    (List.finRange xs.length) listed _ () p (tables_ok (lower p) c v b xs (List.Subset.refl _))

end EH26.Frame.Word53
