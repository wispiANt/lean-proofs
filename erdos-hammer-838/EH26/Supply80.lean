module

public import EH26.Joint74
public import EH26.Pair80
public import EH26.Stage80

/-! What one compiled pass leaves on a line, and the array for all passes on
one line. The generated values at canonical records then equal the values of
each full color's own recipe, at every word and every placement. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Free80
open Std Lean.Grind Linear Trajectory Cert50 Natural Truth67 Records74 EH25.SweepOnline
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open R.Enum (Block basis)
open Order69 (Label)
open scoped Classical
set_option maxHeartbeats 1000000

/-- The row of a term in a recipe, as `Records74.lookup` reads it. -/
def rowOf {C : Type} (r : Recipe C) (T : Tests) : Graph C := fun cs t =>
  (r.table cs)[(Lead52.termsAt T cs.length).idxOf t]?.getD (.zero,0,[])

variable {C J F K : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- One pass on a line c: a tape coherent by its records, and a recipe chosen
by full colors which recovers its marks. -/
structure Supply (iv : P.IVT F) (c : Index → C) where
  B : Type
  s : Schedule B
  «recall» : C → B
  sec : B → C
  left : ∀ b, «recall» (sec b) = b
  tests : Tests
  tape : Index → Tape F
  old : Entries (Group F)
  new : Entries (Group F)
  recipe : Recipe C
  width : Nat
  size : ∀ i, (new.site i).length = width
  profile : Profile s (fun _ _ => False) («recall» ∘ c) tape
  exact : Exact iv c tape tests old new recipe

namespace Supply
variable {iv : P.IVT F} {c : Index → C}

def κ (S : Supply iv c) : C → C := S.sec ∘ S.recall
def graph (S : Supply iv c) : Graph C := rowOf S.recipe S.tests

/-- Free columns exist, with the width of the own columns. -/
theorem free (S : Supply iv c) (paint : Index.painted c) :
    ∃ V, Reproduces iv S.κ c S.tape S.tests S.new S.recipe S.width V :=
  reproduce S.left paint S.profile S.exact S.size

/-- The two recipes give the same sign and the same value for every term. -/
theorem agree (S : Supply iv c) {V : Index → List (Group F)}
    (h : Reproduces iv S.κ c S.tape S.tests S.new S.recipe S.width V)
    {xs : List Index} (inc : Increasing xs) (t : Term) :
    let p := S.graph (xs.map c) t
    let q := S.graph ((xs.map c).map S.κ) t
    p.1 = q.1 ∧ ((q.2.1+1 : Nat) : Int) • dot p.2.2 (S.new.common ++ xs.flatMap S.new.site) =
      ((p.2.1+1 : Nat) : Int) • dot q.2.2 (S.new.common ++ xs.flatMap V) := by
  have e := (h.value xs inc).trans (S.exact.value xs inc).symm
  rw [fill_record] at e
  simp only [Recipe.fill,List.map_map,Function.comp_def,List.flatMap_map] at e
  have nil (d : Divisible (Group F)) (ys : List (Group F)) : root d ys (0,[]) = 0 := by
    have := root_eq d ys (0,[])
    rw [← IntModule.zsmul_natCast_eq_nsmul] at this
    refine free_ordered _ _ (by omega) (this.trans ?_)
    cases ys <;> rfl
  have at' := congrArg (fun ms => ms[(Lead52.termsAt S.tests xs.length).idxOf t]?.getD
    (.zero,(0 : Group F))) e
  have pull (d : Divisible (Group F)) (l : List (EH26.Sweep.Scalar.Field.Sign × Threshold)) (ys : List (Group F)) (i : Nat) :
      (l.map fun a => (a.1,root d ys a.2))[i]?.getD (.zero,(0 : Group F)) =
        ((l[i]?.getD (.zero,0,[])).1,root d ys (l[i]?.getD (.zero,0,[])).2) := by
    rw [List.getElem?_map]
    cases l[i]? with
    | none => exact Prod.ext rfl (nil d ys).symm
    | some => rfl
  simp only [pull] at at'
  let d := Natural.divisible iv
  have one := congrArg Prod.fst at'
  have two := congrArg Prod.snd at'
  simp only [graph,rowOf,List.length_map,List.map_map,Function.comp_def]
  refine ⟨one.symm,?_⟩
  have k₁ := root_eq d (S.new.common ++ xs.flatMap S.new.site)
    ((S.recipe.table (xs.map c))[(Lead52.termsAt S.tests xs.length).idxOf t]?.getD (.zero,0,[])).2
  have k₂ := root_eq d (S.new.common ++ xs.flatMap V)
    ((S.recipe.table (xs.map fun x => S.κ (c x)))[(Lead52.termsAt S.tests xs.length).idxOf t]?.getD
      (.zero,0,[])).2
  rw [← IntModule.zsmul_natCast_eq_nsmul] at k₁ k₂
  rw [← k₁,← k₂,← IntModule.mul_zsmul,← IntModule.mul_zsmul,Int.mul_comm]
  exact congrArg _ two.symm

def both (S : Supply iv c) (V : Index → List (Group F))
    (h : Reproduces iv S.κ c S.tape S.tests S.new S.recipe S.width V) : Both (Group F) C :=
  ⟨S.κ,S.new.common,S.new.site,V,S.width,S.size,h.size⟩
end Supply

/-! ### Generated values -/

variable [DecidableEq C] {a : Nat} (o : EH26.Sweep.Pivot.OrderTable (Label a)) {k d : Nat}
  (l : Block k d) (x : Matrix R k d) (h : R.Enum.Independent x l)

/-- The values which the recipe g produces at the canonical colors κ from the
columns u are the values which each full color's own recipe produces from its
own columns m. The signs agree and the expressions agree at every placement
of every word. -/
def Generates (κ : C → C) (m u : Menu C a) (g : Graph C) : Prop :=
  ∀ (w : List C) (t : Term),
    (entry κ m.common (joint u id) g w t).1 = (entry id m.common (joint m id) g w t).1 ∧
    ∀ (N : Nat) (is : List (Fin N)), is.Pairwise (· < ·) → is.length = w.length →
      Truth70.eval o l x h N (is.map Fin.val) (entry κ m.common (joint u id) g w t).2 =
        Truth70.eval o l x h N (is.map Fin.val) (entry id m.common (joint m id) g w t).2

variable {o l x h}

theorem coloring [Inhabited C] {N : Nat} (is : List (Fin N)) (nd : is.Nodup) (w : List C)
    (len : is.length = w.length) : ∃ ρ : Fin N → C, is.map ρ = w := by
  refine ⟨fun i => w[is.idxOf i]?.getD default,List.ext_getElem (by simpa using len) ?_⟩
  intro i h₁ h₂
  have h₃ : i < is.length := by simpa using h₁
  have at' : is.idxOf is[i] = i := by
    have lt := List.idxOf_lt_length_of_mem (List.getElem_mem h₃)
    have eq : is[is.idxOf is[i]] = is[i] := by
      simpa only [List.idxOf,beq_iff_eq] using! List.findIdx_getElem (w:=lt)
    have far := List.pairwise_iff_getElem.mp nd
    rcases Nat.lt_trichotomy (is.idxOf is[i]) i with q | q | q
    · exact (far _ _ lt h₃ q eq).elim
    · exact q
    · exact (far _ _ h₃ lt q eq.symm).elim
  rw [List.getElem_map,at',List.getElem?_eq_getElem h₂,Option.getD_some]

theorem generates {iv : P.IVT F} {c : Index → C} (paint : Index.painted c) (S : Supply iv c)
    {V : Index → List (Group F)}
    (rep : Reproduces iv S.κ c S.tape S.tests S.new S.recipe S.width V) {m u : Menu C a}
    (twin : Twin o l x h c (S.both V rep) m u) : Generates o l x h S.κ m u S.graph := by
  haveI : Inhabited C := ⟨c ⟨[]⟩⟩
  intro w t
  have line (N : Nat) (g : Fin N → Index) (inc : ∀ i j, i < j → g i < g j)
      (is : List (Fin N)) (s : is.Pairwise (· < ·)) : Increasing (is.map g) :=
    List.pairwise_map.mpr (s.imp fun q => inc _ _ q)
  constructor
  · obtain ⟨xs,inc,e⟩ := Index.word paint w
    have := (S.agree rep inc t).1
    rw [e] at this
    simpa only [entry,List.map_id_fun,id] using this.symm
  intro N is s len
  obtain ⟨ρ,col⟩ := coloring is (s.imp fun q => Fin.ne_of_lt q) w len
  let p := S.graph w t
  let q := S.graph (w.map S.κ) t
  have row := twin.linked N ρ is (times ((q.2.1+1 : Nat) : Int) p.2.2)
    (times ((p.2.1+1 : Nat) : Int) q.2.2) (by
      intro g inc e
      have := (S.agree rep (line N g inc is s) t).2
      have cg : (is.map g).map c = w := by
        rw [List.map_map,← col]
        exact congrArg (fun f => is.map f) e
      rw [cg] at this
      rw [dot_times,dot_times]
      simpa only [Supply.both,List.flatMap_map] using this)
  rw [dot_times,dot_times] at row
  have one := value m id o l x h twin.own.fixed twin.own.own id S.graph w t N ρ is
    (by rw [List.map_id,col])
  have two := value u id o l x h twin.free.fixed twin.free.own S.κ S.graph w t N ρ is
    (by rw [List.map_id,col])
  rw [twin.common] at two
  rw [List.map_id_fun,id] at one
  change ((p.2.1+1 : Nat) : Int) • _ = dot p.2.2 _ at one
  change ((q.2.1+1 : Nat) : Int) • _ = dot q.2.2 _ at two
  rw [← one,← two,← IntModule.mul_zsmul,← IntModule.mul_zsmul,Int.mul_comm ((q.2.1+1 : Nat) : Int)] at row
  have z : (((p.2.1+1)*(q.2.1+1) : Nat) : Int) •
      (Truth70.eval o l x h N (is.map Fin.val) (entry S.κ m.common (joint u id) S.graph w t).2 -
        Truth70.eval o l x h N (is.map Fin.val) (entry id m.common (joint m id) S.graph w t).2) = 0 := by
    rw [AddCommGroup.sub_eq_add_neg,IntModule.zsmul_add,IntModule.zsmul_neg,Int.natCast_mul,row]
    exact AddCommGroup.add_neg_cancel _
  have := free_ordered _ _ (by
    have := Nat.mul_pos (Nat.succ_pos p.2.1) (Nat.succ_pos q.2.1)
    exact Int.ne_of_gt (Int.natCast_pos.mpr this)) z
  grind

end EH26.Frame.Free80
