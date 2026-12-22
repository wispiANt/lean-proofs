module

public import EH26.Chart70

/-! Read physical words at the ambient ranks used by ordered truth charts. -/

@[expose] public section
namespace EH26.Frame.Order71
open Report68 (physical)
open Std Cert50 Describe60 Pass62
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
variable {B : Type} [DecidableEq B] {k d a : Nat}
  (o : Sweep.Pivot.OrderTable (Order69.Label a))
  (block : Block k d) (x : Matrix R k d) (h : Independent x block)
  (u : Truth67.Menu B a) (T : Tests) (back : Bool) (n : Nat) (f : Nat → B)

noncomputable section

def entries : Entries (Formal Nat R) where
  common := u.common.map (Truth70.eval o block x h n [])
  site y := (Truth67.slots u (some (f (pos back n (ix y))))).map (Truth70.eval o block x h n [ix y])

def marks : Marks (Formal Nat R) :=
  (Word53.labels T n).map (Truth70.mark o block x h u (physical back n f))

theorem marks_eq : marks o block x h u T back n f =
    (Truth70.slate o block x h u (physical back n f) T).tests := by
  exact congrArg (fun j => (Word53.labels T j).map (Truth70.mark o block x h u (physical back n f))) (Report68.length back n f).symm

theorem template_eq :
    Value55.template (f ∘ pos back n ∘ ix) (sites n)
      (entries o block x h u back n f) (marks o block x h u T back n f) =
    Truth70.slate o block x h u (physical back n f) T := by
  rw [marks_eq]
  unfold Value55.template Truth70.slate
  simp only [Report68.length]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [physical,sites,entries]

end
end EH26.Frame.Order71
