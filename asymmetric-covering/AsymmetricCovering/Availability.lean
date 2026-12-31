module
public import AsymmetricCovering.Recode
public import AsymmetricCovering.Actions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Distinct outgoing labels are in bijection with the raw moves. -/
@[expose] public section
namespace AsymmetricCovering.Recode
open Finset
noncomputable section
variable {F U : Type} [Field F] [AddCommGroup U] [DecidableEq F] [DecidableEq U]
variable {n Q L : ℕ} (e : Fin Q ≃ F) (g : Fin L ≃ U) (f : Word n → Fin Q × Fin L)

def raw (x : Word n) (y : Fin Q × Fin L) : Move F U :=
  (if h : y.1 ≠ (f x).1 then Units.mk0 (e y.1 - e (f x).1)
    (sub_ne_zero.mpr (e.injective.ne h)) else 1,g y.2 - g (f x).2)

def moves (x : Word n) := (Labeling.distinctUp f x).image (raw e g f x)

omit [DecidableEq F] [DecidableEq U] in
theorem raw_first (x : Word n) (y : Fin Q × Fin L) (h : y.1 ≠ (f x).1) :
    ((raw e g f x y).1 : F) = e y.1 - e (f x).1 := by simp [raw,h]

theorem moves_card (x : Word n) :
    (moves e g f x).card = (Labeling.distinctUp f x).card := by
  apply card_image_of_injOn
  intro y hy z hz he
  have h := congrArg (fun a : Move F U => (a.1 : F)) he
  change ((raw e g f x y).1 : F) = ((raw e g f x z).1 : F) at h
  rw [raw_first e g f x y (mem_filter.mp hy).2,raw_first e g f x z (mem_filter.mp hz).2] at h
  exact Prod.ext (e.injective (sub_left_inj.mp h))
    (g.injective (sub_left_inj.mp (congrArg Prod.snd he : g y.2 - g (f x).2 = g z.2 - g (f x).2)))

def available (x : Word n) (s : Seed F U) :=
  (moves e g f x).image (transform (e (f x).1) s)

def firstCode (s : Seed F U) (x : Word n) : F := s.1 * e (f x).1
def shortCode (s : Seed F U) (x : Word n) : U := g (f x).2 + s.2 (e (f x).1)

theorem realize (x : Word n) (s : Seed F U) (a : Move F U) (h : a ∈ available e g f x s) :
    ∃ i ∉ x, firstCode e f s (insert i x) = firstCode e f s x + a.1 ∧
      shortCode e g f s (insert i x) = shortCode e g f s x + a.2 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨hy,hn⟩ := mem_filter.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  refine ⟨i,(mem_sdiff.mp hi).2,?_,?_⟩
  · simp only [firstCode,transform,Units.val_mul,raw_first e g f x _ hn]
    ring
  · simp only [shortCode,transform,raw_first e g f x _ hn,add_sub_cancel]
    simp only [raw]
    abel

variable [Fintype F] [Fintype Fˣ] [Fintype U]

theorem availability_count (a : Move F U) :
    Fintype.card (Move F U) *
      (∑ x, (univ.filter fun s => a ∈ available e g f x s).card) =
      Fintype.card (Seed F U) * ∑ x, (Labeling.distinctUp f x).card := by
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun x _ => (marginal (e (f x).1) (moves e g f x) a).trans
    (congrArg (_ * ·) (moves_card e g f x))

end
end AsymmetricCovering.Recode
