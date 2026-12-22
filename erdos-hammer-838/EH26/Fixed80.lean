module

public import EH26.Fixed67Compile

/-! The deterministic plan of a private sweep holds on an actual
tape in any ordered field. This is the direction not needed by the reader:
one table of matrix entries, together with the private columns that were
played, satisfies the common formula and the formula of every site. -/

@[expose] public section
set_option maxHeartbeats 1500000
noncomputable section
namespace EH26.Frame.Fixed80
open Std Trajectory Linear Cert50 Cell48 Place49 Syntax60 Natural
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Fill62 (Code evalCode)
open Matrix54 (slot slot_ok)
open Fixed67 (raw col mat siteTest pin every coeff)
set_option linter.unusedSectionVars false
variable {A B F : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F]
local notation "V" => Natural.value F

theorem every_ok (e : Env F) (u : Nat → Group F) (n : Nat) (f : Fin n → Valued.Formula) :
    (every n f).holds V e u ↔ ∀ i, (f i).holds V e u := by
  have aux (l : List (Fin n)) :
      (l.foldr (fun i q => Valued.Formula.both (f i) q) (.pure (.truth true))).holds V e u ↔
        ∀ i ∈ l, (f i).holds V e u := by
    induction l <;> simp_all [Valued.Formula.holds,Sentence.holds]
  exact (aux _).trans (by simp [List.finRange])

theorem pin_ok (e : Env F) (u : Nat → Group F) (q : Term) (i : Nat)
    (h : u i = Valued.value V (q.eval (ops F) e)) : (pin q i).holds V e u := by
  simp only [pin,Valued.Formula.holds,Valued.Lin.eval,h]
  exact ⟨Lean.Grind.Preorder.lt_irrefl _,Lean.Grind.Preorder.lt_irrefl _⟩

theorem supply_eq {I : Type} (w : Valued.Indexed.World Unit I F (Group F)) (xs : List F) :
    Det53.supply w xs = Forward56.bindWorld w xs.reverse := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [Det53.supply,ih,List.reverse_cons]
    funext k is
    simp only [Forward56.bindWorld,binders_append]
    rfl

variable (C : Cert A B) (t : Fin C.m → F)

def env (τ : Tape F) : Env F :=
  binders (binders (read [tail τ]) (List.ofFn t)) (List.ofFn fun k : Fin C.l.width => τ 0 k)

theorem raw_ok (τ : Tape F) (typed : Typed (.play C.s C.l) τ) :
    Subst.Realizes (raw C) (env C t τ) (Place49.row C.s τ) := by
  intro d i k
  unfold raw Place49.row
  split
  · unfold flat
    cases e : (cells C.s)[k]? with
    | none => exact Subst.zero
    | some x =>
      obtain ⟨r,j⟩ := x
      have h := Move55.skip_ok (binders (read [tail τ]) (List.ofFn t))
        (List.ofFn fun k : Fin C.l.width => τ 0 k) (List.length_ofFn) (C.m+r) 0 j
      have g := Move55.skip_ok (read [tail τ]) (List.ofFn t) (List.length_ofFn) r 0 j
      exact h.trans g
  · split
    next h =>
      exact slot_ok (binders (read [tail τ]) (List.ofFn t))
        (fun k : Fin C.l.width => τ 0 k) ⟨k,h⟩
    next h =>
      rw [typed.2 k (Nat.le_of_not_lt h)]
      exact Subst.zero

theorem mat_ok (τ : Tape F) (j : Fin C.m) : (mat C j).eval (ops F) (env C t τ) = t j :=
  (Move55.skip_ok (binders (read [tail τ]) (List.ofFn t))
    (List.ofFn fun k : Fin C.l.width => τ 0 k) (List.length_ofFn) j.val 0 0).trans (slot_ok _ t j)

def monomials (τ : Tape F) (i : Fin C.n) := (C.layout.terms i).eval (ops F) (Place49.row C.s τ)
def coords (b : B) (τ : Tape F) := applyMat (C.layout.readD b t) (monomials C τ)
def value (p : Code C) := evalCode C (fun e => t (C.layout.B e.b e.i e.j)) p

/-- What the stored entries have to say at one position of color `b`. -/
structure Site (b : B) (τ : Tape F) (q : List (Group F)) : Prop where
  typed : Typed (.play C.s C.l) τ
  column : applyMat (C.layout.readB b t) (coords C t b τ) = monomials C τ
  positive : ∀ j, 0 < coords C t b τ j
  pinned : ∀ j : Fin (C.layout.dim b),
    Valued.coordinate q (C.offset+j.val) = Valued.value V (coords C t b τ j)

theorem col_ok (τ : Tape F) (typed : Typed (.play C.s C.l) τ) (i : Fin C.n) :
    (col C i).eval (ops F) (env C t τ) = monomials C τ i :=
  Subst.eval (raw_ok C t τ typed) _

theorem coord_ok (b : B) (τ : Tape F) (typed : Typed (.play C.s C.l) τ)
    (j : Fin (C.layout.dim b)) :
    (Fixed67.coord C b j).eval (ops F) (env C t τ) = coords C t b τ j := by
  simp only [Fixed67.coord,Seed48.dot_ok,mat_ok,col_ok C t τ typed]
  rfl

theorem site_ok (b : B) (τ : Tape F) (q : List (Group F)) (h : Site C t b τ q) :
    (siteTest C b).holds V (env C t τ) (Valued.coordinate q) := by
  refine ⟨(Seed48.every_ok _ _).mpr fun i => ?_,(every_ok _ _ _ _).mpr fun j => ⟨?_,?_⟩⟩
  · simp only [Sentence.holds,Seed48.dot_ok,mat_ok,coord_ok C t b τ h.typed,col_ok C t τ h.typed]
    exact congrFun h.column i
  · change _ < _
    rw [coord_ok C t b τ h.typed,Term.eval,Subst.zero]
    exact h.positive j
  · apply pin_ok
    rw [coord_ok C t b τ h.typed]
    exact h.pinned j

/-- What the common entries have to say about each coefficient. -/
def Common (q : List (Group F)) : Prop := ∀ i : Fin C.polys.length,
  sign (value C t (C.polys.get i)) = C.target (C.polys.get i) ∧
  Valued.coordinate q (C.recipe.oldCommon + (C.terms.length+i.val)) =
    Valued.value V (value C t (C.polys.get i))

/-- **The private plan is satisfied by the tape which was played.** -/
theorem realized (c : Index → B) (τ : Index → Tape F) (a : Entries (Group F)) (xs : List Index)
    (co : Common C t a.common) (at_site : ∀ i, Site C t (c i) (τ i) (a.common ++ a.site i)) :
    Det53.Realized (Fixed67.plan C) c (tail ∘ τ) a xs := by
  refine ⟨(List.ofFn t).reverse,by simp [Fixed67.plan],?_⟩
  simp only [supply_eq,List.reverse_reverse]
  constructor
  · refine (every_ok _ _ _ _).mpr fun i => ?_
    have eq (e : Env F) : (coeff C (C.polys.get i)).eval (ops F) (binders e (List.ofFn t)) =
        value C t (C.polys.get i) := Subst.eval (fun _ _ _ => slot_ok _ t _) _
    refine ⟨(Valued.require_iff _ _ _).mpr ((congrArg sign (eq _)).trans (co i).1),?_⟩
    apply pin_ok
    change Valued.coordinate (a.common ++ []) _ = _
    rw [List.append_nil]
    exact (co i).2.trans (congrArg (Valued.value V) (eq _).symm)
  · intro i n f mem
    obtain ⟨b,_,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl,rfl⟩ : b = c (xs.get i) ∧ C.l.width = n ∧ siteTest C b = f := by
      simpa only [Prod.mk.injEq] using eq
    refine ⟨(List.ofFn fun k : Fin C.l.width => τ (xs.get i) 0 k).reverse,by simp,?_⟩
    simp only [supply_eq,List.reverse_reverse]
    have h := site_ok C t _ _ _ (at_site (xs.get i))
    simpa only [Valued.eval,Forward56.bindWorld,Valued.Indexed.world,Word53.data,List.map_cons,
      List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_apply] using! h

/-- The compiled word condition read by the checker. -/
theorem word (law : Valued.Laws V) (c : Index → B) (τ : Index → Tape F)
    (a : Entries (Group F)) (xs : List Index)
    (co : Common C t a.common) (at_site : ∀ i, Site C t (c i) (τ i) (a.common ++ a.site i)) :
    Word53.word (Fixed67.plan C).source
      (selected (Word53.lower (Fixed67.plan C).source) c (tail ∘ τ) a xs).report :=
  (Word53.check_iff _ _).mp ((Round53.deterministic law (Fixed67.plan C) c (tail ∘ τ) a xs).mpr
    fun _ => realized C t c τ a xs co at_site)

end EH26.Frame.Fixed80
