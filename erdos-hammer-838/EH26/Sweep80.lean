module

public import EH26.Private80
public import EH26.Record78

/-! One private sweep of the invariant by records. It removes a
round which was already played, needs no new move and stays in the field of
the frame. Its answer, plan and recipe see records only, and the conclusion
keeps the full colors with every earlier rule. -/

@[expose] public section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Sweep80
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Cert50 Linear Lead52 Cert64 Private80

section word
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {T : Tests} {P : Placed s l c v iv J (Table65.bound T)}
  (D : Ready P) (a : Entries (Group P.N.F)) (m : Nat)
  (n : List B → Nat) (props : List B → Term → Nat)

theorem active_typed (typed : ∀ i, Typed (.play s l) (v i)) (i : Index) :
    Typed (.play s l) (active D i) := (raw P typed (visit D i)).1

theorem monomials_eq (typed : ∀ i, Typed (.play s l) (v i)) (i : Index) :
    Fixed80.monomials (gen D a m n props) (active D i) =
      P.layout.vector (data P.N.r) (visit D i) := by
  have h : flat s (active D i) = P.N.r.X (visit D i) := (raw P typed (visit D i)).2
  funext j
  change (P.layout.terms j).eval _ (Place49.row s (active D i)) = _
  unfold Place49.row
  rw [h]
  rfl

theorem site (size : ∀ i, (a.site i).length = m) (typed : ∀ i, Typed (.play s l) (v i))
    (i : Index) : Fixed80.Site (gen D a m n props) D.a (Profile50.colors D i) (active D i)
      ((store D a m).common ++ (store D a m).site i) := by
  have lab : (data P.N.r).color (visit D i) = Profile50.colors D i := D.blocks.plan.label _
  have works : ∀ b, (data P.N.r).color (visit D i) = b →
      applyMat (P.layout.readB b D.a) (Unscaled80.coords D b (visit D i)) =
        P.layout.vector (data P.N.r) (visit D i) ∧
      ∀ j, 0 < Unscaled80.coords D b (visit D i) j := by
    rintro _ rfl
    exact (D.works (D.blocks.plan.slot (direction l.back i))).column _ (D.blocks.plan.room _)
  replace works := works _ lab
  have co : Fixed80.coords (gen D a m n props) D.a (Profile50.colors D i) (active D i) =
      Unscaled80.coords D (Profile50.colors D i) (visit D i) := by
    unfold Fixed80.coords
    rw [monomials_eq D a m n props typed]
    rfl
  refine ⟨active_typed D typed i,?_,?_,?_⟩
  · rw [co,monomials_eq D a m n props typed]
    exact works.1
  · rw [co]
    exact works.2
  · intro j
    rw [co,value_eq]
    have len : (store D a m).common.length = a.common.length + (0 + (codes D a m).length) := by
      simp [store]
    change (((store D a m).common ++ (store D a m).site i)[
      a.common.length + (0 + (codes D a m).length) + m + j.val]?).getD 0 = _
    rw [List.getElem?_append_right (by omega),len,
      show a.common.length + (0 + (codes D a m).length) + m + j.val -
        (a.common.length + (0 + (codes D a m).length)) = m + j.val by omega,
      site_get D a m size i _ rfl j]
    rfl

theorem common : Fixed80.Common (gen D a m n props) D.a (store D a m).common := by
  intro i
  have mem : (codes D a m)[i.val]? = some ((codes D a m).get i) := List.getElem?_eq_getElem _
  refine ⟨(sign_ok D a m _ (List.get_mem _ _)).symm,?_⟩
  rw [value_eq]
  change ((store D a m).common[a.common.length + (0 + i.val)]?).getD 0 = _
  simp only [store]
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,Nat.zero_add,
    List.getElem?_map,mem]
  rfl

/-- The word condition of a pass, with its tests and the new entries. -/
def Says (E : Syntax60.Cert A B) : Prop := ∀ xs : List Index,
  Word53.word (Fixed67.plan E).source (Cert50.selected (Word53.lower (Fixed67.plan E).source)
    (Profile50.colors D) (Profile50.older D) (store D a m) xs).report

theorem says (nz : Nonzero (Group P.N.F)) (size : ∀ i, (a.site i).length = m)
    (typed : ∀ i, Typed (.play s l) (v i)) : Says D a m (gen D a m n props) := fun xs =>
  Fixed80.word (gen D a m n props) D.a (Valued.natural P.N.iv nz) _ (active D) _ xs
    (common D a m n props) (site D a m n props size typed)

theorem move {E E' : Syntax60.Cert A B} (e : E = E') (h : Says D a m E') : Says D a m E :=
  e ▸ h

theorem word (nz : Nonzero (Group P.N.F)) (size : ∀ i, (a.site i).length = m)
    (typed : ∀ i, Typed (.play s l) (v i)) (index : List B → Term → Nat) (ar : List Nat) :
    Says D a m (Table66.raw s l (answer D a m index) (step D a m index ar) T) :=
  move D a m (raw_eq D a m index ar) (says D a m _ _ nz size typed)
end word

end EH26.Frame.Sweep80
