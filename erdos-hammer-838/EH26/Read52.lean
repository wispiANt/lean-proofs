module

public import EH26.Observe52

/-! Read a fixed offset of a variable-length report by an integer row.
A constant site width makes every selected position addressable. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Lead52
open Std Lean.Grind Linear
variable {G X I : Type} [IntModule G]

def single : Nat → Row
  | 0 => [1]
  | n+1 => 0 :: single n

theorem at_entry (xs : List G) (j : Nat) (z : G) (h : xs[j]? = some z) :
    dot (single j) xs = z := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons a xs => simp [single,dot,IntModule.one_zsmul,AddCommMonoid.add_zero] ; simpa using h
  | succ j ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      rw [single,dot,IntModule.zero_zsmul,AddCommMonoid.zero_add]
      exact ih _ h

variable {v : X → List G} {f g : X → G}

omit [IntModule G] in
theorem flat_read (w : I → List G) (m : Nat) (hw : ∀ i, (w i).length = m)
    (l : List I) {j : Nat} {i : I} (hi : l[j]? = some i) {k : Nat} {z : G}
    (hz : (w i)[k]? = some z) :
    (l.flatMap w)[j*m+k]? = some z := by
  induction l generalizing j with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      simp at hi
      subst i
      simpa using (List.getElem?_append_left (l₂:=l.flatMap w)
        (List.getElem?_eq_some_iff.mp hz).choose).trans hz
    | succ j =>
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [hw]; omega),hw,
        show j*m+m+k-m = j*m+k by omega]
      exact ih hi

end EH26.Frame.Lead52
