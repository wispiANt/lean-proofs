module

public import EH26.FrameDiagonal
public import EH26.FrameSum

/-! A square change-of-frame matrix on a string. Its two inputs to
the dominance theorem are now field columns, not tropical data. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std

variable {F G : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] {d : Nat}

abbrev Col (F : Type) (d : Nat) := Fin d → F
abbrev Mat (F : Type) (d : Nat) := Fin d → Col F d

def act (M : Mat F d) (x : Col F d) : Col F d :=
  fun r => total (List.finRange d) (fun s => M r s * x s)

def delta (F : Type) [Field F] (r s : Fin d) : F := if r = s then 1 else 0

def error (M : Mat F d) : Mat F d := fun r s => M r s - delta F r s

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem correction (M : Mat F d) (x : Col F d) (r : Fin d) :
    act M x r = x r + act (error M) x r := by
  let g (s : Fin d) := if r = s then x r else (0 : F)
  have hg : total (List.finRange d) g = x r :=
    total_unit _ rows_distinct r (by simp [List.finRange]) _
  unfold act
  rw [← hg,← total_add]
  apply congrArg (total _)
  funext s
  unfold g error delta
  split <;> grind

variable (v : Valuation F G)

def values (x : Col F d) : Col G d := fun r => v.val (x r)

/-- Inequality, including the zero case. -/
def Protects (M : Mat F d) (u : Col G d) : Prop :=
  ∀ r s, error M r s ≠ 0 → v.val (error M r s) + u s < u r

theorem preserve {M : Mat F d} {x : Col F d} (pos : ∀ s, 0 < x s)
    (ok : Protects v M (values v x)) :
    (∀ r, 0 < act M x r) ∧ values v (act M x) = values v x := by
  have hold (r : Fin d) : 0 < act M x r ∧ v.val (act M x r) = v.val (x r) := by
    rw [correction]
    apply v.perturb (pos r)
    apply total_small
    intro s _
    by_cases z : error M r s = 0
    · exact .inl (by rw [z,Semiring.zero_mul])
    right
    rw [v.mul z (Preorder.ne_of_gt (pos s))]
    exact ok r s z
  exact ⟨fun r => (hold r).1,funext fun r => (hold r).2⟩

variable {I : Type} [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]

structure StringAt (M : Mat F d) (w : Col F d) (x : I) (U : I → Col F d) : Prop where
  dense : Dense I
  interior : ∃ a b, a < x ∧ x < b
  atPoint : U x = w
  pos : ∀ i s, 0 < U i s
  pos' : ∀ i r, 0 < act M (U i) r
  growth : Growth (fun i => values v (U i))
  growth' : Growth (fun i => values v (act M (U i)))

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem StringAt.both {M : Mat F d} {w : Col F d} {x : I} {U : I → Col F d}
    (h : StringAt v M w x U) : BothGrow (fun i => values v (U i))
      (fun i => values v (act M (U i))) (fun r s => v.val (M r s)) (fun r s => M r s ≠ 0) := by
  refine ⟨h.dense,h.growth,h.growth',?_,?_⟩
  · intro r
    apply Classical.byContradiction
    intro no
    have z : act M (U x) r = 0 := by
      apply total_zero
      intro s _
      have e : M r s = 0 := Classical.byContradiction fun ne => no ⟨s,ne⟩
      rw [e,Semiring.zero_mul]
    exact Preorder.ne_of_gt (h.pos' x r) z
  · intro i r s win
    have nz (j : Fin d) : U i j ≠ 0 := Preorder.ne_of_gt (h.pos i j)
    have ne : M r s * U i s ≠ 0 := fun e =>
      nz s ((Field.of_mul_eq_zero e).resolve_left win.1)
    have eq := total_leader v (List.finRange d) rows_distinct s (by simp [List.finRange])
      (fun t => M r t * U i t) ne (by
        intro t _ nt e
        have hn : M r t ≠ 0 := fun z => e (by simp only [z,Semiring.zero_mul])
        rw [v.mul hn (nz t),v.mul win.1 (nz s)]
        exact win.2 t hn nt)
    exact eq.2.2.trans (v.mul win.1 (nz s))

theorem StringAt.diagonal {M : Mat F d} {w : Col F d} {x : I} {U : I → Col F d}
    (h : StringAt v M w x U) (r : Fin d) :
    M r r ≠ 0 ∧ v.val (act M w r) = v.val (M r r) + v.val (w r) ∧
      ∀ s, M r s ≠ 0 → s ≠ r → v.val (M r s) + v.val (w s) < v.val (M r r) + v.val (w r) := by
  obtain ⟨a,b,ax,xb⟩ := h.interior
  have d' := (h.both v).diagonal _ _ _ ax xb r
  rw [← h.atPoint]
  exact ⟨d'.1,(h.both v).exactAt _ _ _ d',d'.2⟩

end EH26.Frame
