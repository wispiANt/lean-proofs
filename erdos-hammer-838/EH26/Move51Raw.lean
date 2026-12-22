module

public import EH26.Scheme50

/-! Every Z variable of a raw column belongs to the finite current
tape row. This uses membership in the actual column alphabet, even
for a move whose proposed Z values outside the tape are arbitrary. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Option50 Cert50 Scheme50
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

theorem alphabet {α : List Place49.Slot} {w : List Place49.Slot} {d : Nat}
    (m : w ∈ words α d) : w ⊆ α := by
  induction d generalizing w with
  | zero =>
    simp only [words,List.mem_singleton] at m
    simp [m]
  | succ d ih =>
    rcases List.mem_cons.mp m with e|u
    · simp [e]
    obtain ⟨t,a,r⟩ := List.mem_flatMap.mp u
    obtain ⟨w,q,rfl⟩ := List.mem_map.mp r
    exact List.cons_subset.mpr ⟨a,ih q⟩

omit [DecidableEq B] in
theorem z_cell {k : Nat} (m : (0,k) ∈ cells (.play s l)) : k < l.width := by
  rcases List.mem_append.mp m with p|p
  · obtain ⟨i,h,e⟩ := List.mem_map.mp p
    cases e
    exact List.mem_range.mp h
  obtain ⟨i,_,e⟩ := List.mem_map.mp p
  cases e

omit [DecidableEq B] in
theorem product_slots {w : List Place49.Slot} (h : w ⊆ cells (.play s l))
    {d i k : Nat} (m : (d,i,k) ∈ Fiber.slots (Place49.product s w)) (hz : d ≠ 0) :
    k < l.width := by
  induction w with
  | nil => contradiction
  | cons t w ih =>
    rcases List.mem_append.mp m with u|u
    · obtain ⟨a,b⟩ := t
      cases a with
      | zero =>
        have e : (d,i,k) = (1,0,b) := List.mem_singleton.mp u
        cases e
        exact z_cell (h (.head _))
      | succ a =>
        have e : (d,i,k) = (0,0,(cells s).idxOf (a,b)) := List.mem_singleton.mp u
        exact False.elim (hz (congrArg Prod.fst e))
    exact ih (fun _ p => h (.tail _ p)) u

theorem term_slots (P : Placed s l c v iv J deg) (r : Fin (width (.play s l) deg))
    {d i k : Nat} (m : (d,i,k) ∈ Fiber.slots (P.layout.terms r)) (hz : d ≠ 0) :
    k < l.width := by
  rw [P.code,Place49.terms] at m
  exact product_slots (l:=l) (alphabet (List.get_mem _ _)) m hz

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]
variable (D : Ready P) (f : Map P.N.F K)
  (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) (S : Span50.Samples D)
  (ps : Polys P) (φ : Index → B → Map P.N.F K)

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem raw_congr (i : Index) {z z' : Nat → K}
    (eq : ∀ k < l.width, z k = z' k) : Chart50.raw D f i z = Chart50.raw D f i z' := by
  funext r
  apply Fiber.terms
  intro d j k m
  by_cases h : d = 0
  · simp only [h,if_true]
  simp only [if_neg h,eq _ (term_slots P r m h)]

end EH26.Frame.Move51
