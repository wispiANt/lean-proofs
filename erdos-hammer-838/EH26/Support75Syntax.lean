module

public import EH26.ValuedCompile

/-! Free coordinates of the syntax used by the mixed compiler. A rule
allows a depth, row and column. Inside n scalar binders the rule allows
every depth below n and reads the shifted rule above. -/

@[expose] public section
namespace EH26.Support75
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Valued EH26.Trajectory

abbrev Rule := Nat → Nat → Nat → Prop

/-- The rule inside n further scalar binders. -/
def deep (n : Nat) (P : Rule) : Rule := fun d i j => n ≤ d → P (d-n) i j

variable {P Q R : Rule} {A B : Type}

theorem deep_zero : deep 0 P = P := by
  funext d i j
  simp [deep]

theorem deep_deep (m n : Nat) : deep m (deep n P) = deep (n+m) P := by
  funext d i j
  apply propext
  simp only [deep]
  constructor
  · intro h le
    have := h (by omega) (by omega)
    rwa [show d-m-n = d-(n+m) by omega] at this
  · intro h le lt
    rw [show d-m-n = d-(n+m) by omega]
    exact h (by omega)

theorem deep_low {n d i j : Nat} (h : d < n) : deep n P d i j :=
  fun k => False.elim (Nat.not_le.mpr h k)

theorem deep_add (n d i j : Nat) : deep n P (n+d) i j ↔ P d i j := by
  simp [deep]

theorem deep_succ (d i j : Nat) : deep 1 P (d+1) i j ↔ P d i j := by
  simp [deep]

/-- A renaming of depths that fixes the bound block and moves the rest. -/
theorem deep_ren {n n' : Nat} {f : Nat → Nat}
    (hf : ∀ d, n' ≤ f d → n ≤ d ∧ f d - n' = d - n) (d i j : Nat) :
    deep n P d i j → deep n' P (f d) i j := fun h le => by
  obtain ⟨a,b⟩ := hf d le
  rw [b]
  exact h a

def TermIn (P : Rule) : Term → Prop
  | .int _ => True
  | .var d i j => P d i j
  | .add a b | .mul a b => TermIn P a ∧ TermIn P b

def SentIn (P : Rule) : Sentence → Prop
  | .truth _ => True
  | .equal a b | .less a b => TermIn P a ∧ TermIn P b
  | .neg p => SentIn P p
  | .both p q => SentIn P p ∧ SentIn P q
  | .ex _ _ p => SentIn (deep 1 P) p

def LinIn (P : Rule) : Lin → Prop
  | .zero | .var _ => True
  | .val t => TermIn P t
  | .plus a b => LinIn P a ∧ LinIn P b
  | .scale _ a => LinIn P a

def FormIn (P : Rule) : Formula → Prop
  | .pure p => SentIn P p
  | .cmp a b => LinIn P a ∧ LinIn P b
  | .neg p | .exG p => FormIn P p
  | .both p q => FormIn P p ∧ FormIn P q
  | .exF p => FormIn (deep 1 P) p

def ListIn (P : Rule) (l : List Term) : Prop := ∀ t ∈ l, TermIn P t

theorem TermIn.mono (h : ∀ d i j, P d i j → Q d i j) {t : Term} : TermIn P t → TermIn Q t := by
  induction t with
  | int => exact fun _ => trivial
  | var => exact h _ _ _
  | add _ _ ha hb | mul _ _ ha hb => exact fun k => ⟨ha k.1,hb k.2⟩

theorem TermIn.up {t : Term} (h : TermIn P t) : TermIn (deep 1 P) t.up := by
  induction t with
  | int => trivial
  | var d i j => exact (deep_succ d i j).mpr h
  | add _ _ ha hb | mul _ _ ha hb => exact ⟨ha h.1,hb h.2⟩

/-! Substitution. A map sends each allowed coordinate to an allowed term. -/

def Map (P Q : Rule) (f : Env Term) := ∀ d i j, P d i j → TermIn Q (f d i j)

variable {f g : Env Term}

theorem TermIn.subst (m : Map P Q f) {t : Term} (h : TermIn P t) :
    TermIn Q (Subst.term f t) := by
  induction t with
  | int => trivial
  | var d i j => exact m _ _ _ h
  | add _ _ ha hb | mul _ _ ha hb => exact ⟨ha h.1,hb h.2⟩

theorem Map.lift (m : Map P Q f) : Map (deep 1 P) (deep 1 Q) (Subst.lift f) := by
  intro d i j h
  cases d with
  | zero => exact deep_low (by decide)
  | succ d => exact (m _ _ _ ((deep_succ _ _ _).mp h)).up

theorem SentIn.subst (m : Map P Q f) {p : Sentence} (h : SentIn P p) :
    SentIn Q (Subst.apply f p) := by
  induction p generalizing P Q f with
  | truth => trivial
  | equal | less => exact ⟨h.1.subst m,h.2.subst m⟩
  | neg _ ih => exact ih m h
  | both _ _ ha hb => exact ⟨ha m h.1,hb m h.2⟩
  | ex _ _ _ ih => exact ih m.lift h

theorem Map.join (a : Map Q R g) (b : Map P Q f) :
    Map P R (fun d i j => Subst.term g (f d i j)) :=
  fun d i j h => (b d i j h).subst a

/-! Renaming of depths. -/

def RenOK (P Q : Rule) (f : Ren) := ∀ d i j, P d i j → Q (f d) i j

theorem TermIn.rename {f : Ren} (h : RenOK P Q f) {t : Term} :
    TermIn P t → TermIn Q (renameT f t) := by
  induction t with
  | int => exact fun _ => trivial
  | var => exact h _ _ _
  | add _ _ ha hb | mul _ _ ha hb => exact fun k => ⟨ha k.1,hb k.2⟩

theorem RenOK.bump {f : Ren} (h : RenOK P Q f) : RenOK (deep 1 P) (deep 1 Q) (bump f) := by
  intro d i j
  cases d with
  | zero => exact fun _ => (deep_low (by decide) : deep 1 Q 0 i j)
  | succ d => exact fun k => (deep_succ _ _ _).mpr (h _ _ _ ((deep_succ _ _ _).mp k))

theorem SentIn.rename {f : Ren} (h : RenOK P Q f) {p : Sentence} :
    SentIn P p → SentIn Q (renameS f p) := by
  induction p generalizing P Q f with
  | truth => exact fun _ => trivial
  | equal | less => exact fun k => ⟨k.1.rename h,k.2.rename h⟩
  | neg _ ih => exact ih h
  | both _ _ ha hb => exact fun k => ⟨ha h k.1,hb h k.2⟩
  | ex _ _ _ ih => exact ih h.bump

theorem LinIn.rename {f g : Ren} (h : RenOK P Q f) {l : Lin} :
    LinIn P l → LinIn Q (renameL f g l) := by
  induction l with
  | zero | var => exact fun _ => trivial
  | val => exact TermIn.rename h
  | plus _ _ ha hb => exact fun k => ⟨ha k.1,hb k.2⟩
  | scale _ _ ih => exact ih

theorem FormIn.rename {f g : Ren} (h : RenOK P Q f) {p : Formula} :
    FormIn P p → FormIn Q (Valued.rename f g p) := by
  induction p generalizing P Q f g with
  | pure => exact SentIn.rename h
  | cmp => exact fun k => ⟨k.1.rename h,k.2.rename h⟩
  | neg _ ih | exG _ ih => exact ih h
  | both _ _ ha hb => exact fun k => ⟨ha h k.1,hb h k.2⟩
  | exF _ ih => exact ih h.bump

theorem lift_lt {n d : Nat} {f : Ren} (h : d < n) : Valued.lift n f d = d := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => rfl
    | succ d => simp only [Valued.lift,bump,ih (by omega : d < n)]

theorem lift_ge {n d : Nat} {f : Ren} (h : n ≤ d) : Valued.lift n f d = f (d-n) + n := by
  induction n generalizing d with
  | zero => simp [Valued.lift]
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [Valued.lift,bump,ih (by omega : n ≤ d)]
      rw [show d+1-(n+1) = d-n by omega]
      omega

/-! Finite conjunctions. -/

theorem all_in {X : Type} (l : List X) (f : X → Sentence) (h : ∀ x ∈ l, SentIn P (f x)) :
    SentIn P (Sentence.all l f) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨h _ (.head _),ih fun y m => h y (.tail _ m)⟩

end EH26.Support75
