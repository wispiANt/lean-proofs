module

public import EH26.Generated71

@[expose] public section
namespace EH26.Frame.Batch71
open Batch69 Trajectory Cert50 Cert64 Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum Test69
variable {A B : Type} [DecidableEq A] [DecidableEq B] {a : Nat} (O : Sweep.Pivot.OrderTable (Order69.Label a))
  (s : Schedule A) (z : Round A B) (ans : Answer) (p : Step) (T : Tests)
  (b : Base) (l : Block b.rows b.cols)
  (rows : Slots68.Rows z.new.length a)
  (os : List (List B × Term × Field.Sign × Truth67.Expr a))

def part : Part b.alphabet :=
  let raw := Table66.pass s z ans p T
  let u := Slots68.menu raw (code z) rows os
  let m := Pivot69.menu l u raw.tests z.back (decode z) rows (legal z)
  ⟨Pass71.clauses O z b l rows os m (Fit70.order z.back O) raw,
    [Truth70.job O s z ans p T b l u]⟩

theorem generated (ts : List Step) (V : Tests) (x : b.pattern.Data)
    {ps : List (Part b.alphabet)} (acc : (batch b ts V ps).description.Accepts x)
    (mem : part O s z ans p T b l rows os ∈ ps) :
    (Generated71.record O s z ans p T b l ts V [] rows os).description.Accepts x :=
  one b ts V x acc _ mem ts V

end EH26.Frame.Batch71
