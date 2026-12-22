module

public import EH26.Support75Lower
public import EH26.Table66

/-! Support of the combinators used by generated programs: substitutions
that skip or raise binders, finite conjunctions, tuples, quotients and
the source connectives of ranks, dispatch and scalar blocks. -/

@[expose] public section
namespace EH26.Support75
open EH26.Sweep.Scalar EH26.Valued EH26.Valued.Indexed EH26.Trajectory EH26.Frame

variable {P Q R : Rule} {A B : Type} {f g : Env Term}

theorem SentIn.cast {m n : Nat} (h : m = n) {p : Sentence} (hp : SentIn (deep m P) p) :
    SentIn (deep n P) p := h ▸ hp

theorem FormIn.cast {m n : Nat} (h : m = n) {p : Formula} (hp : FormIn (deep m P) p) :
    FormIn (deep n P) p := h ▸ hp

theorem deep_one (n : Nat) : deep n (deep 1 P) = deep (n+1) P := by
  rw [deep_deep,Nat.add_comm]

/-- Every term satisfies the trivial rule. -/
theorem TermIn.top (t : Term) : TermIn (fun _ _ _ => True) t := by
  induction t with
  | int | var => trivial
  | add _ _ ha hb | mul _ _ ha hb => exact ⟨ha,hb⟩

/-- A substitution that sends every coordinate to an allowed term. -/
theorem subst_all (h : ∀ d i j, TermIn Q (f d i j)) (t : Term) : TermIn Q (Subst.term f t) :=
  (TermIn.top t).subst fun d i j _ => h d i j

theorem Map.skip (n : Nat) : Map P (deep n P) (Initial54.skipN n) :=
  fun d i j h => (deep_add n d i j).mpr h

theorem Map.raise (m : Map P Q f) (n : Nat) : Map (deep n P) (deep n Q) (Cell48.raise f n) := by
  induction n with
  | zero =>
    rw [deep_zero,deep_zero]
    exact m
  | succ n ih =>
    have h := ih.lift
    rw [deep_deep,deep_deep] at h
    exact h

theorem subLin_in (m : Map P Q f) {l : Lin} (h : LinIn P l) : LinIn Q (Move55.subLin f l) := by
  induction l with
  | zero | var => trivial
  | val => exact TermIn.subst m h
  | plus _ _ ha hb => exact ⟨ha h.1,hb h.2⟩
  | scale _ _ ih => exact ih h

theorem msub_in (m : Map P Q f) {p : Formula} (h : FormIn P p) : FormIn Q (Move55.sub f p) := by
  induction p generalizing P Q f with
  | pure => exact SentIn.subst m h
  | cmp => exact ⟨subLin_in m h.1,subLin_in m h.2⟩
  | neg _ ih | exG _ ih => exact ih m h
  | both _ _ ha hb => exact ⟨ha m h.1,hb m h.2⟩
  | exF _ ih => exact ih m.lift h

/-! Sentences. -/

theorem every_in (k : Nat) (p : Fin k → Sentence) (h : ∀ i, SentIn P (p i)) :
    SentIn P (Seed48.every k p) := all_in _ _ fun _ _ => h _

theorem dot_in {k : Nat} (a b : Fin k → Term) (ha : ∀ i, TermIn P (a i))
    (hb : ∀ i, TermIn P (b i)) : TermIn P (Seed48.dot a b) := by
  unfold Seed48.dot
  induction List.finRange k with
  | nil => trivial
  | cons i l ih => exact ⟨⟨ha i,hb i⟩,ih⟩

theorem slot_in {m n : Nat} (i : Fin m) (h : m ≤ n) : TermIn (deep n P) (Matrix54.slot i) :=
  deep_low (by have := i.isLt; omega)

theorem allBlock_in (n : Nat) {p : Sentence} (h : SentIn (deep n P) p) :
    SentIn P (Cell48.all n p) := by
  induction n generalizing P with
  | zero => rwa [deep_zero] at h
  | succ n ih =>
    apply ih
    rwa [deep_one]

theorem someTuple_in (n : Nat) {p : Sentence} (h : SentIn (deep n P) p) :
    SentIn P (Matrix54.someTuple n p) := allBlock_in n h

theorem signed_in (u : Field.Sign) {t : Term} (h : TermIn P t) : SentIn P (Matrix54.signed u t) := by
  cases u
  · exact ⟨h,trivial⟩
  · exact ⟨h,trivial⟩
  · exact ⟨trivial,h⟩

theorem invTest_in {n m N : Nat} (L : Seed48.Layout B n m) (b : B) (h : m ≤ N) :
    SentIn (deep N P) (Matrix54.invTest L b) :=
  every_in _ _ fun i => every_in _ _ fun j =>
    ⟨dot_in _ _ (fun _ => slot_in _ h) (fun _ => slot_in _ h),by split <;> trivial⟩

theorem same_in (n : Nat) {p : Sentence} (h : SentIn (deep n (Cells T)) p) :
    SentIn (Cells T) (Support56.same n p) := by
  have m (i : Nat) : Map (Cells T) (Cells T) (Support56.project i) := by
    intro d a j hd
    unfold Support56.project
    split
    · exact hd
    · trivial
  apply allBlock_in
  have q := SentIn.subst ((m 0).raise n) h
  have r := SentIn.subst ((m 1).raise n) h
  exact ⟨⟨q,r⟩,⟨r,q⟩⟩

theorem project_map' (T : Nat → Nat → Prop) (i : Nat) : Map (Cells T) (Cells T) (Support56.project i) := by
  intro d a j hd
  unfold Support56.project
  split
  · exact hd
  · trivial

theorem uniqueTest_in {p : Sentence} (h : SentIn (deep 1 P) p) :
    SentIn (deep 1 P) (Cells.Fiber.uniqueTest p) := by
  refine ⟨h,?_⟩
  show SentIn (deep 1 (deep 1 P)) _
  rw [deep_deep]
  have m : Map (deep 1 P) (deep (1+1) P) Cells.Fiber.skip := by
    intro d i j hd
    cases d with
    | zero => exact deep_low (by omega)
    | succ d =>
      show deep 2 P (d+2) i j
      rw [Nat.add_comm]
      exact (deep_add 2 d i j).mpr ((deep_succ _ _ _).mp hd)
  exact ⟨SentIn.subst m h,deep_low (by omega),deep_low (by omega)⟩

theorem sweepNames_in {ps : List Sentence} (h : ∀ p ∈ ps, SentIn (deep 1 P) p) :
    SentIn P (Sweep53.names ps) :=
  all_in _ _ fun p m => uniqueTest_in (h p m)

theorem interval_in {p : Sentence} (h : SentIn (deep 1 P) p) : SentIn P (Cell48.interval p) := by
  have g : Map P (deep 2 P) (fun d i j => .var (d+2) i j) := by
    intro d i j hd
    show deep 2 P (d+2) i j
    rw [Nat.add_comm]
    exact (deep_add 2 d i j).mpr hd
  have q := SentIn.subst g.lift h
  have r2 : deep 1 (deep 2 P) = deep 3 P := by rw [deep_deep]
  have r3 : deep 1 (deep 1 (deep 1 P)) = deep 3 P := by rw [deep_deep,deep_deep]
  rw [r2] at q
  show SentIn (deep 1 (deep 1 (deep 1 P))) (Cell48.iffTest _ _)
  rw [r3]
  have y : SentIn (deep 3 P) (.both (.less (.var 2 0 0) (.var 0 0 0)) (.less (.var 0 0 0) (.var 1 0 0))) :=
    ⟨⟨deep_low (by omega),deep_low (by omega)⟩,⟨deep_low (by omega),deep_low (by omega)⟩⟩
  exact ⟨⟨q,y⟩,⟨y,q⟩⟩

theorem shape_in (n : Nat) {p : Sentence} (h : SentIn (deep n P) p) : SentIn P (Cell48.shape n p) := by
  induction n generalizing p with
  | zero => rwa [deep_zero] at h
  | succ n ih =>
    refine ⟨ih (show SentIn (deep 1 (deep n P)) p by rwa [deep_deep]),allBlock_in n ?_⟩
    exact interval_in (by rwa [deep_deep])

/-! Mixed formulas. -/

theorem existsTuple_in (n : Nat) {p : Formula} (h : FormIn (deep n P) p) :
    FormIn P (Initial54.existsTuple n p) := by
  induction n generalizing P with
  | zero => rwa [deep_zero] at h
  | succ n ih =>
    apply ih
    rwa [deep_one]

theorem allRows_in (n : Nat) (p : Fin n → Formula) (h : ∀ i, FormIn P (p i)) :
    FormIn P (Move55.allRows n p) := by
  unfold Move55.allRows
  induction List.finRange n with
  | nil => trivial
  | cons i l ih => exact ⟨h i,ih⟩

theorem matchQ_in {ts : List Term} (n : Nat) (h : ∀ t ∈ ts, TermIn P t) :
    FormIn P (Initial54.matchQ ts n) := by
  induction ts generalizing n with
  | nil => trivial
  | cons t ts ih =>
    have ht := h t (.head _)
    exact ⟨⟨⟨ht,trivial⟩,⟨trivial,ht⟩⟩,ih _ fun u m => h u (.tail _ m)⟩

theorem quotient_in {x y : Term} {p : Formula} (hx : TermIn P x) (hy : TermIn P y)
    (hp : FormIn (deep 1 P) p) : FormIn P (Move55.quotient x y p) :=
  ⟨⟨⟨hy.up,deep_low (by omega)⟩,hx.up⟩,hp⟩

theorem mpositive_in (n : Nat) : FormIn (deep 1 P) (Move55.positive n) :=
  ⟨⟨trivial,deep_low (by omega)⟩,⟨⟨⟨deep_low (by omega),trivial⟩,⟨trivial,deep_low (by omega)⟩⟩,trivial⟩⟩

theorem small_in (same : Bool) (i j : Nat) : FormIn (deep 1 P) (Move55.small same i j) := by
  have ht : TermIn (deep 1 P) (Move55.errTerm same) := by
    unfold Move55.errTerm
    exact ⟨deep_low (by omega),by split <;> trivial⟩
  exact ⟨⟨ht,trivial⟩,⟨ht,trivial⟩,trivial⟩

/-! Source connectives. -/

theorem fields_in {S : Rule} (n : Nat) {f g : Nat} {p : Frame.Word53.Source B}
    (h : SrcIn S ⟨f+n,g⟩ p) : SrcIn S ⟨f,g⟩ (Sweep53.fields n p) := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih => exact ih (f := f+1) (by rwa [show f+1+n = f+(n+1) by omega])

theorem allOf_in {S : Rule} {d : Depth} {X : Type} (fn : X → Rank54.Program B) (l : List X)
    (h : ∀ x ∈ l, SrcIn S d (fn x)) : SrcIn S d (Rank54.allOf fn l) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨h x (.head _),ih fun y m => h y (.tail _ m)⟩

theorem restrict_in {S : Rule} {d : Depth} (back pred : Bool) (n : Nat) :
    SrcIn S d (Rank54.restrict (C := B) back pred n) := by
  refine ⟨by split <;> trivial,allOf_in _ _ fun _ _ => trivial⟩

theorem moves_in {S : Rule} {d : Depth} (back : Bool) (cap : Nat) (p : Bool → Nat → Rank54.Program B)
    (h : ∀ pred n, SrcIn S d (p pred n)) : SrcIn S d (Rank54.moves back cap p) :=
  allOf_in _ _ fun pred _ => allOf_in _ _ fun n _ => ⟨restrict_in back pred n,h pred n⟩

theorem whenAt_in {S : Rule} {d : Depth} (k : Nat) (P' : B → Prop) {p : Rank54.Program B}
    (h : SrcIn S d p) : SrcIn S d (Dispatch55.whenAt k P' p) := ⟨trivial,h⟩

theorem dispatch_in {S : Rule} {d : Depth} (bs : List B) (k : Nat) (p : B → Rank54.Program B)
    (h : ∀ b ∈ bs, SrcIn S d (p b)) : SrcIn S d (Dispatch55.dispatch bs k p) :=
  allOf_in _ _ fun b m => whenAt_in _ _ (h b m)

theorem ranked_in {S : Rule} {d : Depth} {p : Frame.Word53.Source B} (h : SrcIn S d p) :
    SrcIn S d (Combined55.ranked p) := by
  induction p generalizing d with
  | literal | guard | atom => exact h
  | neg _ ih | block _ _ ih => exact ih h
  | both _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | scalar _ _ ih => exact ih h

end EH26.Support75
