module

public import EH26.Pivot67

/-! Only equal-prior changes need to agree. The proof extracts this
condition from the two allowed-move witnesses in the actual game. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Pivot67
open Std Lean.Grind Linear Trajectory Cert50 Syntax60 AtlasVisit56 Describe60
open Sweep Sweep.Flags Symbols61
open EH26.Sweep.Scalar.Field (Sign)

variable {A B I K J H L D : Type} {a r : Nat}
  [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
  [DecidableEq K] [DecidableLT K]
  (C : Cert A B) (U : Ultra I) (p : Input C U (Formal Nat K))
  (m : Pivot57.Menu a r D L H) (t : Keys J L) (b : Blocks a J H) (β : Basis H K)
  (code : B → Fin a) (ss : (Nat → B) → List Sign)
local notation "M" => Formal Nat K


variable (legal : Fin a → Fin a → Bool)
    (compat : ∀ x y, C.l.prior x = C.l.prior y → legal (code x) (code y) = true)
    (size : Symbols62.Sizes C U p b code)
    (base : Fin C.m → Scalar U)
    (counts : ∀ f : Nat → B, Word53.countNZ (ss f) =
      (Symbols61.lower m t b β p.xs.length (code ∘ f)).length)
local notation "gm" => Syntax60.game C U base M (Symbols62.input C U p m t b β code ss)
include size counts compat in
theorem pairs [DecidableEq D] [DecidableEq L] (o : Pivot.OrderTable L)
    (fit : Fits m t β.directions o p.xs.length) (ok : Pivot67.Matches legal m t b p.xs.length)
    (passed : Pivot.test m.table m.cat β.directions o r = true) :
    Direct59.Pairs (gm) := by
  intro f allow i hi d hd
  have h := formalPairs legal m t o b β (gm) code
    (fun _ x y hx hy => compat x y (Eq.trans hx (Eq.symm hy))) fit ok passed f allow i hi d hd
  obtain ⟨col,vals⟩ := Symbols62.option C U p m t b β code ss size base f i hi d
  rw [Symbols62.lower C U p m t b β code ss base counts,Symbols62.lower C U p m t b β code ss base counts,
      col,vals,Symbols62.earlier C U p m t b β code ss size base f i hi,
      Symbols62.earlier C U p m t b β code ss size base _ i hi,
      Symbols62.column C U p m t b β code ss size base _ i hi,
      Symbols62.common C U p m t b β code ss size base]
  exact h

section
open Pass62 Menu62
variable {n : Nat} [DecidableEq D] [DecidableEq L] (hn : 0 < n) (old : Nat → A)
  (prefixData : WordData B (Formal Nat K))
local notation "p" => Pass62.input C U hn old prefixData (fun _ _ _ => 0)
local notation "q" => Symbols62.input C U (p) m t b β code ss

include compat in
theorem checked (size : Symbols62.Sizes C U (p) b code)
    (counts : ∀ f : Nat → B, Word53.countNZ (ss f) =
      (Symbols61.lower m t b β n (code ∘ f)).length)
    (o : Pivot.OrderTable L) (fit : Fits m t β.directions o n) (ok : Pivot67.Matches legal m t b n)
    (passed : Pivot.test m.table m.cat β.directions o r = true)
    (names : ∀ cs, C.names cs = Lead52.termsAt C.priorTests cs.length)
    (stable : ∀ f g, Replies C (n:=n) old f → Replies C (n:=n) old g → ss f = ss g)
    (words : ∀ f, Rank54.word C.tests C.program (reportOf C U hn old prefixData m t b β code ss f) ∧ C.check (reportOf C U hn old prefixData m t b β code ss f))
    (sub : ∀ f us, us.Sublist (sites n) →
      C.check (Value55.template (f ∘ (q).rank) us ((q).entries f) []).report) :
    Checked C U hn old (data C U hn old prefixData m t b β code ss) := by
  have len : (p).xs.length = n := count n
  refine ⟨⟨names,Symbols62.lengths C U (p) m t b β code ss size,
    Symbols62.width C U (p) m t b β code ss size,?_,words,sub⟩,?_⟩
  · intro f g hf hg
    apply Symbols62.stable C U (p) m t b β code ss f g
    exact stable f g (fun i hi => hf i (len.symm ▸ hi)) (fun i hi => hg i (len.symm ▸ hi))
  · exact Pivot67.pairs C U (p) m t b β code ss legal compat size (fun _ => 0)
      (by rw [len]; exact counts) o (by rw [len]; exact fit) (by rw [len]; exact ok) passed

end
end EH26.Frame.Pivot67
