module

public import EH26.Record78

/-! The address table of an answered stage. Compute the table directly from
the pass once the number of nonzero incoming tests is known at each word. -/

@[expose] public section
set_option maxHeartbeats 4000000
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Address80
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open EH25.SweepOnline (orient orient_map)
open Cert50 Linear Sweep51 Option50 Sweep50 Lead52 Cert64 Answer74 Accept74
variable {A B C F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {v : Index → Tape F} {iv : P.IVT F} {T : Tests}
  {«recall» : C → B} {κ : Index → C} {old : Entries (Group F)} {u : Rules C} {n : Nat}

/-- The address table of a pass, once the number of nonzero incoming tests
is known at each word. All other offsets are read off the pass. -/
def address (E : Syntax60.Cert A B) (count : List B → Nat) : Slots B :=
  Table66.slots (Table66.prefixOf E.l.new) E count

theorem prefix_eq {xs ys : List B} {b : B} {zs : List B} (nd : zs.Nodup)
    (e : zs = xs ++ b::ys) : Table66.prefixOf zs b = xs := by
  subst e
  have out : b ∉ xs := fun h => (List.nodup_append.mp nd).2.2 b h b List.mem_cons_self rfl
  rw [Table66.prefixOf,List.idxOf_append,if_neg out]
  simp

/-- Two descriptions of the offsets of one store agree. -/
theorem slots_eq {A K Z Y : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
    [IsLinearOrder K] [Lean.Grind.OrderedRing K] {A' : Type}
    (S : Scheme K A B (Group K) Z Y) (E : Syntax60.Cert A' B) (a : Entries (Group K)) (m : Nat)
    (count : List B → Nat) (back : Bool) (turn : E.l.back = back) (nd : E.l.new.Nodup) (colors : S.colors = E.l.new)
    (dim : S.dim = E.layout.dim) (size : S.q.length = E.size)
    (co : E.recipe.oldCommon = a.common.length) (lo : E.recipe.oldLocal = m) :
    address E count = (S.offsets a m count).slots back S.dim S.q.length := by
  have wide (bs : List B) : S.widths bs = E.widths bs := by
    simp only [Scheme.widths,Syntax60.Cert.widths,dim,size]
  have cut (b : B) : S.cut b = Table66.prefixOf E.l.new b := by
    obtain ⟨tail,e⟩ := S.splitAt b
    exact (prefix_eq nd (colors ▸ e)).symm
  have eq : S.offsets a m count = Table66.offsets (Table66.prefixOf E.l.new) E count := by
    unfold Scheme.offsets Table66.offsets Fill62.block Scheme.maxWidth
    simp only [wide,cut,colors,dim,size,co,lo]
  unfold address Table66.slots
  rw [eq,dim,size,turn]

section offsets
variable {c : Index → B} {J : Window} {P : Placed s l c v iv J (Table65.bound T)}
  {D : Ready P} (w : Witnesses D) (a : Entries (Group (w.U.Power P.N.F))) (m : Nat)
  (index : List B → Term → Nat) (ar : List Nat)

/-- The store of an answered step is addressed by the table of its pass. -/
theorem address_eq (nd : l.new.Nodup) (count : List B → Nat) :
    ((scheme w (codes w a m)).offsets a m count).slots l.back (scheme w (codes w a m)).dim
        (scheme w (codes w a m)).q.length =
      address (Table66.pass s l (answer w a m index) (step w a m index ar) T) count := by
  rw [pass_eq w a m index ar nd]
  symm
  refine slots_eq (scheme w (codes w a m)) _ a m count l.back ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact nd
  · rfl
  · rfl
  rotate_left
  · rfl
  · rfl
  change (qValues D (codes w a m) (diagonal w.U)).length = (exprs D).length + (codes w a m).length
  simp [qValues,Option50.slots,exprs]

theorem addressed (nd : l.new.Nodup) (size : ∀ i, (a.site i).length = m) (S : Tests)
    (count : List B → Nat) (counted : ∀ xs, Increasing xs →
      (nonzero (lower (scheme w (codes w a m)) l.back S w.lifted
        ((scheme w (codes w a m)).store l.back a) xs)).length =
          count (xs.map (scheme w (codes w a m)).color)) :
    Addresses (scheme w (codes w a m)) l.back S w.lifted ((scheme w (codes w a m)).store l.back a)
      (address (Table66.pass s l (answer w a m index) (step w a m index ar) T) count) := by
  rw [← address_eq w a m index ar nd count]
  have len (i : Index) (x : B) : ((scheme w (codes w a m)).optionQ i x).length =
      (scheme w (codes w a m)).q.length := by
    change (qValues D _ (w.φ i x)).length = (qValues D _ (diagonal w.U)).length
    simp [qValues]
  exact ((scheme w (codes w a m)).packed l.back a len size counted).addresses
end offsets

end EH26.Frame.Address80
