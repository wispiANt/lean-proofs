module

public import EH26.Search58Guards

/-! Compile all order, predecessor, option and protected-site tests of
Round55.full into the guard alphabet used by Search57. -/

@[expose] public section
namespace EH26.Frame.Search58
open Search57

structure Input (B : Type) where
  common : Word53.Source B
  back : Bool
  cap : Nat
  dim : Nat
  width : Nat
  colors : List B
  compatible : B → B → Bool
  incoming : Bool → Valued.Formula
  tests : Response55.Atoms B

namespace Input
variable {B : Type} [DecidableEq B] (i : Input B)

def answer (n : Nat) (b : B) : Raw B :=
  fields i.dim (.both
    (dispatch i.colors (n+1) (fun c => .atom () [n+1] (i.tests.offer c b)))
    (every (fun j => dispatch i.colors (j+1) (fun c =>
      .atom () [j+1] (i.tests.protect c))) (List.range n)))

def response (n : Nat) : Raw B :=
  fields i.width (every (fun b => whenColor (n+1)
    (i.compatible b) (i.answer n b)) i.colors)

def move (pred : Bool) (n : Nat) : Raw B :=
  .neg (fields i.dim (.neg (.neg (.both
    (.atom () [if pred then 0 else n+1] (i.incoming (!pred))) (.neg (i.response n))))))

def source : Raw B := .both (plain i.common) (moves i.back i.cap i.move)

def compile := i.source.compile ()
end Input

end EH26.Frame.Search58
