module

public import EH26.Cert50Store

/-! A coherent profile determines the number of nonzero observations
in each pattern. Thus the storage scheme has selectors without any
indiscernibility hypothesis on old entries or on the option values. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Lean.Grind Natural Trajectory Place49
open EH25.SweepOnline (orient orient_map)
open EH26.Sweep.Scalar.Field.Uni
variable {G I : Type}

theorem count_eq {w z : Marks G} (h : w.map Prod.fst = z.map Prod.fst) :
    (nonzero w).length = (nonzero z).length := by
  induction w generalizing z with
  | nil => rw [show z = [] by simpa using h.symm]
  | cons a w ih =>
    cases z with
    | nil => simp at h
    | cons b z =>
      simp only [List.map_cons,List.cons.injEq] at h
      have t := ih h.2
      by_cases e : b.1 = .zero <;> simp [nonzero,h.1,e] at t ⊢ <;> exact t

theorem nonzero_flat (f : I → Marks G) (xs : List I) :
    nonzero (xs.flatMap f) = xs.flatMap (fun i => nonzero (f i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,← ih]
    exact List.filterMap_append

variable {C A B F Z Y : Type} [Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] {iv : P.IVT F} {s : Schedule B}
  {«recall» : C → B} {c : Index → C} {v : Index → Tape F} (T : Tests)

theorem shape (iv : P.IVT F) (dense : Index.painted c) (profile : Profile s (fun _ _ => False) («recall» ∘ c) v) :
    ∃ count : List C → Nat, ∀ xs, Increasing xs →
      (nonzero ((parts xs).flatMap (actual T v))).length = count (xs.map c) := by
  classical
  have initial : Complete s «recall» iv T c v ⟨[],fun _ => []⟩
      (.check (fun _ => True) (fun _ _ => True)) :=
    ⟨dense,profile,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
  let pattern (ws : List C) := ∃ xs, Increasing xs ∧ xs.map c = ws
  let n (ws : List C) :=
    if h : pattern ws then (nonzero (actual T v h.choose)).length else 0
  have eq (xs : List Index) (inc : Increasing xs) :
      (nonzero (actual T v xs)).length = n (xs.map c) := by
    have m : pattern (xs.map c) := ⟨xs,inc,rfl⟩
    rw [show n (xs.map c) = _ from dif_pos m]
    exact count_eq (initial.signs inc m.choose_spec.1 m.choose_spec.2.symm)
  refine ⟨fun ws => ((parts ws).map n).sum,fun xs inc => ?_⟩
  dsimp only
  rw [nonzero_flat,List.length_flatMap,parts_map,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun ys m =>
    eq ys (List.Pairwise.sublist (parts_mem.mp m) inc))

variable (D : Scheme F A C (Group F) Z Y) (back : Bool) (old : Entries (Group F))

theorem selectors (iv : P.IVT F) {n : Nat} (size : ∀ x, (old.site x).length = n)
    (lengths : ∀ i b, (D.optionQ i b).length = D.q.length)
    (dense : Index.painted (D.color ∘ direction back))
    (profile : Profile s (fun _ _ => False) («recall» ∘ (D.color ∘ direction back)) v) :
    ∃ L, Addresses D back T v (D.store back old) L := by
  obtain ⟨count,k⟩ := shape (iv:=iv) T dense profile
  let num (xs : List C) := count (orient back xs)
  refine ⟨_,(D.packed back old lengths size (count:=num) (v:=v) (T:=T) ?_).addresses⟩
  intro xs x
  have m := k _ (turn_inc back x)
  simpa only [num,lower,viewed,selected,turn,List.map_map,Function.comp_def,Profile50.involution,orient_map]
    using m

end EH26.Frame.Cert50
