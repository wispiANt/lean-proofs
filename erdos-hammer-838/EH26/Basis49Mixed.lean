module

public import EH26.Basis49Extension

/-! Apply to all reduced local tests. Group arguments
are arbitrary and remain fixed. If the value group is trivial, scalar
elimination is unnecessary and the formula becomes pure directly. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Lean.Grind Std Cells Natural Cell48 Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {F : Type} [Lean.Grind.Field F] [LT F] {A : F → Prop} {X Y γ : List F}
  {e e' : Env F}

theorem Tracks.term (ints : ∀ z, A ((ops F).int z))
    (tracks : ∀ d i j, Tracks A X Y (e d i j) (e' d i j)) (p : Term) :
    Tracks A X Y (p.eval (ops F) e) (p.eval (ops F) e') := by
  induction p with
  | int z => exact .const (ints z)
  | var d i j => exact tracks d i j
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

theorem Tracks.binders (z : A ((ops F).int 0)) (all : ∀ d i j, A (e d i j))
    (len : X.length = Y.length) (d i j : Nat) :
    Tracks A X Y (Cell48.binders e X d i j) (Cell48.binders e Y d i j) := by
  by_cases h : d < X.length
  · have lookup (Z : List F) (u : d < Z.length) :
        Cell48.binders e Z d i j = if i = 0 ∧ j = 0 then Z[d]?.getD 0 else (ops F).int 0 := by
      clear h
      induction Z generalizing d with
      | nil => simp at u
      | cons z Z ih =>
        cases d with
        | zero => simp [Cell48.binders,Fiber.push,extend,Nat.lt_one_iff]; grind
        | succ d => exact ih d (by simpa using u)
    rw [lookup X h,lookup Y (by omega)]
    split
    · exact .coord _
    · exact .const z
  have k : d = X.length + (d-X.length) := by omega
  have l : d = Y.length + (d-X.length) := by omega
  have x : Cell48.binders e X d i j = e (d-X.length) i j := by
    exact (congrArg (fun d => Cell48.binders e X d i j) k).trans (Cell48.shifted e X _ _ _)
  have y : Cell48.binders e Y d i j = e (d-X.length) i j := by
    exact (congrArg (fun d => Cell48.binders e Y d i j) l).trans (Cell48.shifted e Y _ _ _)
  rw [x,y]
  exact .const (all _ _ _)

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem Basis.mixed (basis : Basis A X γ) (h : Forced A X Y)
    (same : Fixed A X Y γ) (ints : ∀ z, A ((ops F).int z))
    (tracks : ∀ d i j, Tracks A X Y (e d i j) (e' d i j))
    (laws : Laws (Natural.value F)) (u : Nat → Group F) (p : Formula) :
    p.holds (Natural.value F) e u ↔ p.holds (Natural.value F) e' u := by
  have tag (t : Term) : sign (t.eval (ops F) e) = sign (t.eval (ops F) e') := by
    have r := Tracks.term ints tracks t
    have a := h.lt r h.order.zero
    have b := h.order.eq r h.order.zero
    unfold sign
    split <;> split <;> grind
  have lin (l : Lin) : l.eval (Natural.value F) e u = l.eval (Natural.value F) e' u := by
    induction l with
    | zero | var => rfl
    | val t =>
      have r := Tracks.term ints tracks t
      have z := h.order.eq r h.order.zero
      have v := (basis.transfer h same r).2
      simp only [Lin.eval,Valued.value]
      split <;> split <;> first | rfl | exact v | grind
    | plus _ _ a b => rw [Lin.eval,Lin.eval,a,b]
    | scale _ _ a => rw [Lin.eval,Lin.eval,a]
  have agree (t : Test Bool) :
      t.run (Natural.value F) e u = t.run (Natural.value F) e' u := by
    induction t with
    | leaf => rfl
    | ask x _ ih => rw [Test.run,Test.run,tag,ih]
    | lt l _ _ a b => rw [Test.run,Test.run,a,b,lin]
  rw [← Formula.reduce_iff laws,← Formula.reduce_iff laws,agree]

theorem trivial_group (zero : ¬Linear.Nonzero (Group F)) (p : Formula) :
    ∃ q : Sentence, ∀ (e : Env F) (u : Nat → Group F),
      p.holds (Natural.value F) e u ↔ q.holds (ops F) e := by
  induction p with
  | pure p => exact ⟨p,fun _ _ => Iff.rfl⟩
  | cmp a b =>
    refine ⟨.truth false,fun e u => ?_⟩
    rw [Formula.holds]
    exact iff_of_false (fun h => zero ⟨_,show 0 < b.eval (Natural.value F) e u -
      a.eval (Natural.value F) e u by grind⟩) (by simp [Sentence.holds])
  | neg _ ih =>
    obtain ⟨q,h⟩ := ih
    exact ⟨.neg q,fun e u => not_congr (h e u)⟩
  | both _ _ ih jh =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨q,k⟩ := jh
    exact ⟨.both p q,fun e u => and_congr (h e u) (k e u)⟩
  | exF _ ih =>
    obtain ⟨q,h⟩ := ih
    refine ⟨.ex 1 1 q,fun e u => ?_⟩
    rw [Formula.holds,Fiber.one]
    exact exists_congr fun x => h _ _
  | exG _ ih =>
    obtain ⟨q,h⟩ := ih
    refine ⟨q,fun e u => ?_⟩
    rw [Formula.holds]
    exact ⟨fun ⟨_,t⟩ => (h _ _).mp t,fun t => ⟨0,(h _ _).mpr t⟩⟩

/-- Free tuple X is replaced by Y. The remaining field parameters are
in A and all the group parameters u are unchanged. -/
theorem Basis.mixed_cell (basis : Basis A X γ) (iv : P.IVT F)
    (ints : ∀ z, A ((ops F).int z))
    {bs : List (Band F)} (force : Forces (Fiber.language (fun _ => A)) 0 X bs)
    (m : Inside bs X) (m' : Inside bs Y) (same : Fixed A X Y γ)
    (all : ∀ d i j, A (e d i j)) (u : Nat → Group F) (p : Formula) :
    p.holds (Natural.value F) (binders e X) u ↔
      p.holds (Natural.value F) (binders e Y) u := by
  by_cases nz : Linear.Nonzero (Group F)
  · have h : Forced A X Y := by
      apply forced _ _ _ force m m'
      · simpa only [ops,Lean.Grind.Ring.intCast_zero] using ints 0
      · simpa only [ops,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one] using ints (-1)
      · simpa only [ops,Lean.Grind.Ring.intCast_one] using ints 1
    have t := Tracks.binders (ints 0) all ((inside_length m).trans (inside_length m').symm)
    exact basis.mixed h same ints t (Valued.natural iv nz) u p
  obtain ⟨q,k⟩ := trivial_group nz p
  rw [k,k]
  have lang := language_env A e all q
  exact ⟨fun t => force _ lang t Y m',
    fun t => Classical.byContradiction fun b => force _ (Fiber.neg lang) b Y m' t⟩

end EH26.Frame.Basis49
