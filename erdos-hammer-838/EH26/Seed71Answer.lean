module

public import EH26.Order71Slots
public import EH26.Seed71Next
public import EH26.Support71

/-! Consecutive answered rounds using the same basis and rank arity.
The preceding table's support follows from compilation, and its entries
are read directly from the preceding answer, including on a reverse pass. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed71
open Linear Std Trajectory Cert50 Syntax60 Describe60 Pass62
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Chain65 (word)
open scoped Classical
set_option maxHeartbeats 2000000
variable {X A B : Type} [DecidableEq A] [DecidableEq B] {n k d a c : Nat}
  (o : Sweep.Pivot.OrderTable (Order69.Label a)) (valid : Truth70.Valid o)
  (C : Cert A B) (D : Cert X A)
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Truth67.Menu B a)
  (decode : Fin c → A) (code : A → Fin c)
  (rs : Slots68.Rows c a)
  (observations : List (List A × Term × Field.Sign × Truth67.Expr a))
local notation "v" => Slots68.menu D code rs observations
local notation "obs" => Marks68.observe l v D.tests D.l.back decode n
local notation "b" => Slots68.blocks l n D.l.back rs obs
local notation "t" => Fit70.keysFor D.l.back o n
local notation "pr" => Order71.pre o l x h n D code rs
local notation "es" => Chain68.entries D pr t b (basis x l h) code

include valid in
theorem afterAnswer (div : Divisible (Formal Nat R))
    {prev : Cert64.Chain X} {step : Cert64.Step}
    (made : Support71.Local (.answer prev step D))
    (ok : Seed69.checkRows C l u v D.recipe (D.priorTests.map Prod.fst) = true)
    (old : Nat → A) :
    Cert50.nonzero (Order71.marks o l x h u C.tests C.l.back n (seed C n old)) =
    Cert50.nonzero (Chain65.afterAnswer div D es n (word n old)) := by
  have bound (cs : List A) (miss : cs.length ∉ D.priorTests.map Prod.fst) :
      D.recipe.table cs = [] := by
    have eq := made cs miss
    rw [Marks68.previous] at eq
    exact List.map_eq_nil_iff.mp eq
  let f := old ∘ pos D.l.back n
  have e : Chain68.physical D n f = word n old := by
    apply List.map_congr_left
    intro i hi
    simp [f,inv _ (List.mem_range.mp hi)]
  have prior : (word n old).map D.l.prior = word n (D.l.prior ∘ old) := List.map_map ..
  apply nextValues o valid C l x h u v D.recipe div old _ bound ok (fun bs => es (bs.map D.l.prior) bs)
  · have base := Order71.common o l x h n D code rs obs observations (D.l.prior ∘ old) f
    rw [e,← prior] at base
    exact base
  · intro i
    have pointEq := Order71.site o l x h n D code rs obs observations
      (D.l.prior ∘ old) f i.val i.isLt
    rw [e,← prior] at pointEq
    simp only [Order71.entries,index,f,Function.comp_apply,inv _ i.isLt] at pointEq
    exact pointEq

end EH26.Frame.Seed71
