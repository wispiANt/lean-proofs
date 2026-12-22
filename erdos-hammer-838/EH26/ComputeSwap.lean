module

public import EH26.ComputeBase
public import EH26.Decoder72

@[expose] public section
set_option linter.unusedVariables false
namespace EH26
open Trajectory Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt

/-! ## Color types passed to a continuation -/
namespace ComputeOpen
open EH25.SweepOrder EH25.SweepCodes
variable {u : Family}

noncomputable section
def outEq {L : Type} (eq : DecidableEq L) (xs : List (Node u)) : DecidableEq (Out L xs) :=
  letI := eq
  letI := pathEq xs
  inferInstance

def walk (t : OptionTable u) {R : Type}
    (k : (L : Type) → DecidableEq L → Machine u L → R) (ks : List Nat) :
    (L : Type) → DecidableEq L → Machine u L → R :=
  List.rec (motive:=fun _ => (L : Type) → DecidableEq L → Machine u L → R) k
    (fun i _ ih _ eq m => ih _ (outEq eq (members (nodes u) (chrono t) i)) (m.step t i)) ks

/-- Run `k` on the compiled machine and its color type. -/
def over (t : OptionTable u) {R : Type}
    (k : (L : Type) → DecidableEq L → Machine u L → R) : R :=
  walk t k (List.range (nodes u).length) Unit (inferInstanceAs (DecidableEq Unit)) (initial u)

theorem walk_eq (t : OptionTable u) {R : Type}
    (k : (L : Type) → DecidableEq L → Machine u L → R) (ks : List Nat) :
    ∀ (L : Type) (m : Machine u L) (it : Interpreter m.sched),
      walk t k ks L it.eq m = k (finish t m ks).Color (interpret t m it ks).eq (finish t m ks).machine := by
  induction ks with
  | nil => intro L m it; rfl
  | cons i ks ih =>
    intro L m it
    letI := it.eq
    letI := pathEq (members (nodes u) (chrono t) i)
    exact ih _ (m.step t i) (it.add (m.round (members (nodes u) (chrono t) i)
      (!forwards (nodes u) (chrono t) i)))

theorem over_eq (t : OptionTable u) {R : Type}
    (k : (L : Type) → DecidableEq L → Machine u L → R) :
    over t k = k (compile t).Color (interpreter t).eq (compile t).machine :=
  walk_eq t k _ Unit (initial u) Interpreter.start
end

end ComputeOpen
open ComputeOpen

namespace ComputeOpen
noncomputable section
variable {u : Family}

def proposals (u : Family) : List (Proposal u) :=
  (alternatives u).flatMap fun a => over a fun _ _ m => (candidates (m.exams a)).map (Prod.mk a)
theorem proposals_eq : Script.proposals = proposals := by
  funext u
  simp only [proposals,over_eq]
  rfl

open Frame Frame.Cert50 Frame.Cert64 Frame.Wire70

def terminal (t : OptionTable u) : Tests := over t fun _ _ m => End66.tests m t
theorem terminal_eq : @Parser70.terminal = @terminal := by
  funext u t
  rw [terminal,over_eq]
  rfl

section
variable {L : Type} [DecidableEq L] (m : Machine u L) (t : OptionTable u)

def read72At (p : Wire72.Packet) (o : Sweep.Pivot.OrderTable (Order69.Label (p.2.1+1))) :
    Option (Search57.Description Nat) :=
  if OrderWire71.check o then
    match Wire72.inputs p with
    | [] => none
    | w::ws => Parser72.finish t m (Wire72.base p) (Wire72.block p) o (Parser70.terminal t) w ws
  else none

end

def read72 (t : OptionTable u) (p : Wire72.Packet)
    (o : Sweep.Pivot.OrderTable (Order69.Label (p.2.1+1))) :=
  over t fun _ eq m => @read72At _ _ eq m t p o
theorem read72_eq : @Parser72.read = @read72 := by
  funext u t p o
  exact (over_eq t fun _ eq m => @read72At _ _ eq m t p o).symm

end

end ComputeOpen

theorem SwapOf.EH26.Geo.Words.Game.Translate.Script.proposals :
    @_root_.EH26.Geo.Words.Game.Translate.Script.proposals = @ComputeOpen.proposals := proposals_eq
theorem SwapOf.EH26.Frame.Parser70.terminal :
    @_root_.EH26.Frame.Parser70.terminal = @ComputeOpen.terminal := terminal_eq

theorem SwapOf.EH26.Frame.Parser72.read :
    @_root_.EH26.Frame.Parser72.read = @ComputeOpen.read72 := read72_eq
/-! ## Recursion on families of types -/
open Frame Frame.Cert50 Frame.Cert64

theorem SwapOf.EH26.Frame.Place49.cells :
    @Frame.Place49.cells = fun {A} (s : Schedule A) =>
      Schedule.rec (motive:=fun _ _ => List (Nat × Nat)) []
        (fun _ r ih => (List.range r.width).map (fun j => (0,j)) ++ ih.map fun x => (x.1+1,x.2)) s := by
  funext A s
  induction s with
  | start => rfl
  | play s r ih => exact congrArg (fun x => (List.range r.width).map (fun j => (0,j)) ++
      x.map fun x => (x.1+1,x.2)) ih

theorem SwapOf.EH26.Frame.Marks68.support :
    @Frame.Marks68.support = fun {Y} (c : Chain Y) =>
      Chain.rec (motive:=fun _ _ => List Nat) (fun T => T.map Prod.fst)
        (fun _ _ c _ => c.priorTests.map Prod.fst)
        (fun _ p _ _ _ T _ => T.map Prod.fst ++ Marks68.extra p) c := by
  funext Y c
  cases c <;> rfl

theorem SwapOf.EH26.Frame.Marks68.previous :
    @Frame.Marks68.previous = fun {Y} (c : Chain Y) =>
      Chain.rec (motive:=fun Y _ => List Y → List Sweep.Scalar.Field.Sign)
        (fun T xs => Start66.signs T xs.length)
        (fun _ _ c _ xs => (c.recipe.table xs).map Prod.fst)
        (fun _ _ _ _ r _ _ xs => (r.table xs).map Prod.fst) c := by
  funext Y c
  cases c <;> rfl

theorem SwapOf.EH26.Frame.Run70.Top.chain :
    @Run70.Top.chain = fun {a} {Y} (s : Run70.Top a Y) =>
      Run70.Top.rec (motive:=fun Y _ => Chain Y) (fun T => .start T)
        (fun q p D _ _ _ _ => .answer q p D) s := by
  funext a Y s
  cases s <;> rfl

theorem SwapOf.EH26.Frame.Run70.edge :
    @Run70.edge = fun {a k d} {B} [DecidableEq B] l u {Y} [DecidableEq Y] (s : Run70.Top a Y) =>
      Run70.Top.rec (motive:=fun Y _ => DecidableEq Y → Syntax60.Cert Y B → Bool)
        (fun _ _ C => Seed69.check C u)
        (fun _ _ D _ write rows os _ C =>
          Seed69.checkRows C l u (Slots68.menu D write rows os) D.recipe (D.priorTests.map Prod.fst))
        s inferInstance := by
  funext a k d B _ l u Y _ s
  cases s <;> rfl

namespace ComputeOpen
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
variable {α a : Nat}

/-- The common recursion of the three schedule builders. -/
noncomputable def build {V : Type}
    (next : (A B : Type) → DecidableEq A → DecidableEq B → Schedule A → Round A B → V → Tests →
      Option (Tests × (Run70.Output α a A → Option (Run70.Output α a B))))
    {Y : Type} (eq : DecidableEq Y) (s : Schedule Y) (vs : List V) (T : Tests) :
    Option (Run70.Output α a Y) :=
  Schedule.rec (motive:=fun Y _ => DecidableEq Y → List V → Tests → Option (Run70.Output α a Y))
    (fun _ vs T => match vs with
      | [] => some ⟨.start T,[]⟩
      | _::_ => none)
    (fun {A B} s z ih eq vs T => match vs with
      | [] => none
      | v::vs => match next A B (@Table66.priorEq _ _ z eq) eq s z v T with
        | none => none
        | some (T',push) => (ih (@Table66.priorEq _ _ z eq) vs T').bind push) s eq vs T
end ComputeOpen

theorem SwapOf.EH26.Frame.Run72.build :
    @Run72.build = fun {a} O b l {Y} [DecidableEq Y] s vs T =>
      ComputeOpen.build (fun _ _ _ _ s z v T => some (Run72.lower s z v T,Run72.push O b l s z v T))
        inferInstance s vs T := by
  funext a O b l Y eq s vs T
  induction s generalizing vs T with
  | start => cases vs <;> rfl
  | play s z ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      letI := Table66.priorEq z
      exact congrArg (fun x => Option.bind x (Run72.push O b l s z v T)) (ih _ vs (Run72.lower s z v T))

/-! ## Core definitions -/

theorem SwapOf.Fin.induction.go.{u} :
    @Fin.induction.go.{u} = fun {n : Nat} {motive : Fin (n+1) → Sort u} (zero : motive 0)
        (succ : ∀ i : Fin n, motive i.castSucc → motive i.succ) i hi =>
      Nat.rec (motive:=fun i => (hi : i < n+1) → motive ⟨i,hi⟩) (fun _ => zero)
        (fun i ih hi => succ ⟨i,Nat.lt_of_succ_lt_succ hi⟩ (ih (Nat.lt_of_succ_lt hi))) i hi := by
  funext n M z s i hi
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (s ⟨i,_⟩) (ih _)

theorem SwapOf.List.get!Internal.{u} :
    @_root_.List.get!Internal.{u} = fun {A : Type u} [Inhabited A] as i =>
      List.rec (motive:=fun _ => Nat → A) (fun _ => default)
        (fun a _ ih i => Nat.rec (motive:=fun _ => A) a (fun i _ => ih i) i) as i := by
  funext A _ as i
  induction as generalizing i with
  | nil => cases i <;> rfl
  | cons a as ih => cases i with
    | zero => rfl
    | succ i => exact ih i

end EH26
