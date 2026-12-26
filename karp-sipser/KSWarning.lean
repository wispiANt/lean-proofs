module

public import Std

@[expose] public section
namespace KSWarning
variable {L R : Type} (E : L → R → Prop)

def msg : Nat → L → R → Prop
  | 0 => fun _ _ => False
  | t+1 => fun u v => ∀ w, w ≠ v → E u w →
      ∃ x, x ≠ u ∧ E x w ∧ msg t x w

def full (t : Nat) (u : L) : Prop :=
  ∀ w, E u w → ∃ x, x ≠ u ∧ E x w ∧ msg E t x w

theorem mono (t : Nat) (u : L) (v : R) (h : msg E t u v) :
    msg E (t+1) u v := by
  induction t generalizing u v with
  | zero => exact False.elim h
  | succ t ih =>
    intro w hw e
    obtain ⟨x, hx, ex, m⟩ := h w hw e
    exact ⟨x, hx, ex, ih x w m⟩

theorem twoSenders (t : Nat) (u : L) (v : R)
    (hu : full E t u) (e : E u v) :
    msg E (t+1) u v ∧ ∃ x, x ≠ u ∧ E x v ∧ msg E (t+1) x v := by
  obtain ⟨x, hx, ex, m⟩ := hu v e
  exact ⟨fun w _ ew => hu w ew, x, hx, ex, mono E t x v m⟩

/-- Right survivors of exhaustive left-leaf deletion satisfy this condition. -/
def Stable (S : R → Prop) : Prop :=
  ∀ u v, E u v → S v → ∃ w, w ≠ v ∧ E u w ∧ S w

theorem blocks (S : R → Prop) (hs : Stable E S) (t : Nat)
    (u : L) (v : R) (e : E u v) (m : msg E t u v) : ¬ S v := by
  induction t generalizing u v with
  | zero => exact False.elim m
  | succ t ih =>
    intro sv
    obtain ⟨w, hw, ew, sw⟩ := hs u v e sv
    obtain ⟨x, _, ex, mx⟩ := m w hw ew
    exact ih x w ex mx sw

/-- A nonexposable vertex has a matched partner whose other neighbours
are nonexposable and are not matched to that partner. -/
def Locked (D : L → Prop) (M : L → R → Prop) : Prop :=
  ∀ u, ¬ D u → ∃ v, E u v ∧ M u v ∧
    ∀ x, x ≠ u → E x v → ¬ D x ∧ ¬ M x v

theorem forced (D : L → Prop) (M : L → R → Prop) (h : Locked E D M)
    (t : Nat) (u : L) (v : R) (m : msg E t u v) (nd : ¬ D u) : M u v := by
  induction t generalizing u v with
  | zero => exact False.elim m
  | succ t ih =>
    obtain ⟨w, ew, mw, hw⟩ := h u nd
    by_cases eq : w = v
    · exact eq ▸ mw
    obtain ⟨x, hx, ex, mx⟩ := m w eq ew
    obtain ⟨nx, nm⟩ := hw x hx ex
    exact False.elim (nm (ih x w mx nx))

theorem certificate (D : L → Prop) (M : L → R → Prop) (h : Locked E D M)
    (S : R → Prop) (hs : Stable E S) (t : Nat) (u : L) (hu : full E t u) :
    D u ∧ ∀ v, E u v → ¬ S v := by
  constructor
  · apply Classical.byContradiction
    intro nd
    obtain ⟨w, ew, _, hw⟩ := h u nd
    obtain ⟨x, hx, ex, mx⟩ := hu w ew
    obtain ⟨nx, nm⟩ := hw x hx ex
    exact nm (forced E D M h t x w mx nx)
  · intro v ev
    obtain ⟨x, _, echild, mx⟩ := hu v ev
    exact blocks E S hs t x v echild mx

#print axioms twoSenders
#print axioms certificate
end KSWarning
