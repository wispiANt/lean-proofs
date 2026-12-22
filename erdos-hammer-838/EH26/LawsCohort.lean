module

public import EH26.LawsActive

/-! Disintegrate the actual tree law and realize every class by
a common denominator pre-pruning census. -/

@[expose] public section
noncomputable section
namespace EH26.Laws.Source
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X : Type} {k d K S C : Nat} {ρ : Rat} (s : Source X k d) (w : s.Sample)

structure Cohort where
  u : Partition (s.Class w) (Law (Grid X)) (s.ledger w).law
  tree : ∀ i, u.T i → Law (Grid X)
  all : ∀ f, (s.ledger w).law.mean (fun i => (u.law i).mean (fun t => f (tree i t))) =
    (s.tree w (s.mixed w) true).trees.mean f
  read : ∀ i t z, Occurs (tree i t) z → s.cls w z.1 = i
  generated : ∀ i t, Occurs (s.tree w (s.mixed w) true).trees (tree i t)
  N : s.Class w → Nat
  pos : ∀ i, 0 < N i
  rows : ∀ i, u.T i → List (Grid X)
  count : ∀ i t, (rows i t).length = N i
  counted : ∀ i t, Counted (tree i t) (rows i t) id

variable (l : Tape X k d K S) (p : 0 < ρ) (b : s.Checks w K S C)

include p b l in
theorem cohort : Nonempty (s.Cohort w) := by
  obtain ⟨u,v,g,_⟩ := (s.space w l p b).make
  let h := Space.rows u v
  let a (i) := (h i).choose_spec
  let r (i) (t : u.T i) := (a i).2 t
  exact ⟨u,v.tree,v.all,v.read,g,fun i => (h i).choose,fun i => (a i).1,
    fun i t => (r i t).choose,fun i t => (r i t).choose_spec.1,
    fun i t => (r i t).choose_spec.2⟩

namespace Cohort
variable {s w} (z : s.Cohort w)

def joint : Joint (s.ledger w) z.u.T z.u.law (s.pruning w l b p) s.F.q where
  many := s.F.many
  grid_eq := rfl
  tree := z.tree
  all := z.all
  read := z.read

variable (i : s.Class w)

theorem row_pos (t : z.u.T i) : 0 < (z.rows i t).length := by rw [z.count]; exact z.pos i

def first (t : z.u.T i) := (z.rows i t)[0]'(z.row_pos i t)
def band (t : z.u.T i) := (z.first i t).2

theorem occurs {t : z.u.T i} {x : Grid X} (hx : x ∈ z.rows i t) :
    Occurs (z.tree i t) x := (z.counted i t).occurs hx

theorem common (t : z.u.T i) (x : Grid X) (hx : Occurs (z.tree i t) x) :
    x.2 = z.band i t := by
  have e := (s.splits w (s.mixed w) true).imp
    (R:=Separates (fun x y => x.2 = y.2)) (fun _ _ a _ h _ u => (a _ h _ u).2.1)
  exact Process.common Prod.snd e (z.generated i t) hx (z.occurs i (List.getElem_mem ..))

theorem inside (t : z.u.T i) : z.band i t < s.F.q :=
  ((s.mixed w).valid (z.first i t)
    (support (z.generated i t) (z.occurs i (List.getElem_mem ..)))).2

include l p b in
theorem balanced (j : Nat) (hj : j < s.F.q) :
    (s.F.q:Rat)*freq (z.u.trees i) (z.band i) j = (z.u.trees i).length :=
  (z.joint l p b).balanced i (s.positive w i) (z.u.trees i) (z.u.positive i) rfl
    (z.band i) (z.common i) j hj

end Cohort

end EH26.Laws.Source
