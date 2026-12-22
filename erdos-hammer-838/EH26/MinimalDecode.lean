module

public import EH26.FieldEliminate
public import EH26.MinimalRecover
public import EH26.MinimalStack

/-! Recover the original target system after any number of reductions.
The embedding and restriction are fixed before the final parameters. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Min47
open Std Trajectory Gap45 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C F K : Type} [Lean.Grind.Field F] [LT F] [Lean.Grind.Field K] [LT K]

abbrev Map (F K : Type) [Lean.Grind.Field F] [LT F] [Lean.Grind.Field K] [LT K] :=
  Field.Embedding (ops F) (ops K)

def transport (e : Map F K) (r : World C F) (t : List Bool) : World C K :=
  ⟨r.color ∘ copy t,r.colors,fun i j => e.map (r.X (copy t i) j),
    fun i j => e.map (r.Z (copy t i) j),fun i j => e.map (r.base i j),r.goals⟩

def compose (U : Ultra Trials) (e : Map (U.Power F) K) : Map F K where
  map x := e.map (diag U x)
  int n := e.int n
  add x y := e.add (diag U x) (diag U y)
  mul x y := e.mul (diag U x) (diag U y)
  lt x y := (e.lt (diag U x) (diag U y)).trans (U.const _)
  eq x y := (e.eq (diag U x) (diag U y)).trans (Ultra.pack_eq.trans (U.const _))

theorem rows_map (e : Map F K) (X : Index → Nat → F) (is : List Index) (i j : Nat) :
    e.map (Data.rows X is i j) = Data.rows (fun a b => e.map (X a b)) is i j := by
  simp only [Data.rows]
  cases is[i]? with
  | none => simpa only [Subst.zero] using e.int 0
  | some => rfl

theorem shift (e : Map F K) (r : World C F) (t u : List Bool) :
    restrict (transport e r t) u = transport e r (t++u) := by
  have h : copy (t++u) = copy t ∘ copy u := by
    funext i
    simp [copy,List.append_assoc]
  simp only [restrict,transport,h,Function.comp_def]

theorem commute (U : Ultra Trials) (e : Map (U.Power F) K) (r : World C F)
    (s : Support) (t u : List Bool) (m : Nat) (g : Sentence) :
    transport e (liftWorld U (reduce r s t m g)) u =
      reduce (transport (compose U e) r []) s (t++u) m g := by
  have h : copy (t++u) = copy t ∘ copy u := by
    funext i
    simp [copy,List.append_assoc]
  have b : (fun i j => (compose U e).map (exterior r s i j)) =
      exterior (transport (compose U e) r []) s := by
    funext i j
    simp only [exterior,transport]
    split
    · rfl
    all_goals exact rows_map _ _ _ _ _
  simp only [transport,liftWorld,reduce,h,Function.comp_def]
  rw [show (fun i j => e.map (diag U (exterior r s i j))) =
      exterior (transport (compose U e) r []) s from b]
  rfl

def identityMap (F : Type) [Lean.Grind.Field F] [LT F] : Map F F :=
  ⟨id,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

end EH26.Frame.Min47
