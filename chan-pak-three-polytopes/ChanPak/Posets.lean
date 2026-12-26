module

public import ChanPak.Interfaces

@[expose] public section


/-!
# Padding finite marked posets

Adding a new greatest element preserves both extension counts. Apply PaperLib's
last-element recurrence twice, once before and once after deleting the mark.
The recurrence also handles the empty poset after both deletions.
-/

noncomputable section
open scoped Classical
namespace ChanPak

private theorem remove_greatest {A : Type} [PartialOrder A] [Finite A]
    (a : A) (ha : ∀ b : A, b ≤ a) :
    Order.linearExtensionCount A = Order.linearExtensionCount {b : A // b ≠ a} := by
  let _ : OrderTop A := { top := a, le_top := ha }
  have hs : {u : A | IsMax u}.toFinite.toFinset = {a} := by
    ext b
    simp [isMax_iff_eq_top, show (⊤ : A) = a from rfl]
  rw [Order.linearExtensionCount_eq_sum_isMax, hs, Finset.sum_singleton]

/-- Adjoin one top while keeping the original mark. -/
def adjoinTop (P : Marked) : Marked where
  carrier := WithTop P.carrier
  finiteCarrier := inferInstanceAs (Fintype (Option P.carrier))
  mark := ↑P.mark
  minimal := by
    intro b hb
    cases b using WithTop.recTopCoe with
    | top => exact le_top
    | coe a => exact WithTop.coe_le_coe.mpr (P.minimal (WithTop.coe_le_coe.mp hb))

theorem size_adjoinTop (P : Marked) : size (adjoinTop P) = size P + 1 :=
  Fintype.card_option

theorem count_adjoinTop (P : Marked) : count (adjoinTop P) = count P := by
  let A := adjoinTop P
  let t : A.carrier := (⊤ : WithTop P.carrier)
  let e : P.carrier ≃o {a : A.carrier // a ≠ t} := {
    toFun a := ⟨(a : WithTop P.carrier), WithTop.coe_ne_top⟩
    invFun b := WithTop.untop b.val b.property
    left_inv a := WithTop.untop_coe a
    right_inv b := Subtype.ext (WithTop.coe_untop b.val b.property)
    map_rel_iff' := WithTop.coe_le_coe }
  exact (remove_greatest t (fun b => @le_top (WithTop P.carrier) _ _ b)).trans
    e.linearExtensionCount_eq.symm

theorem deleted_adjoinTop (P : Marked) : deleted (adjoinTop P) = deleted P := by
  let t : Rest (adjoinTop P) :=
    ⟨(⊤ : WithTop P.carrier), Ne.symm WithTop.coe_ne_top⟩
  have ht : ∀ b : Rest (adjoinTop P), b ≤ t := by
    intro b
    change b.val ≤ (⊤ : WithTop P.carrier)
    exact @le_top (WithTop P.carrier) _ _ b.val
  have hnt (b : {b : Rest (adjoinTop P) // b ≠ t}) : b.val.val ≠ (⊤ : WithTop P.carrier) :=
    fun h => b.property (Subtype.ext h)
  let e : Rest P ≃o {b : Rest (adjoinTop P) // b ≠ t} := {
    toFun a := ⟨⟨(a.val : WithTop P.carrier), fun h => a.property (WithTop.coe_inj.mp h)⟩,
      fun h => WithTop.coe_ne_top (congrArg Subtype.val h)⟩
    invFun b := ⟨WithTop.untop b.val.val (hnt b), by
      intro h
      apply b.val.property
      exact (WithTop.coe_untop b.val.val (hnt b)).symm.trans (congrArg WithTop.some h)⟩
    left_inv a := Subtype.ext (WithTop.untop_coe a.val)
    right_inv b := Subtype.ext (Subtype.ext (WithTop.coe_untop b.val.val (hnt b)))
    map_rel_iff' := WithTop.coe_le_coe }
  exact (remove_greatest t ht).trans e.linearExtensionCount_eq.symm

/-- Pad a marked poset to any prescribed larger cardinality by adding a terminal chain. -/
theorem padding (P : Marked) (m : ℕ) (h : size P ≤ m) : Padding P m := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨P, rfl, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨U, hs, hc, hd⟩ := ih
    exact ⟨adjoinTop U, (size_adjoinTop U).trans (congrArg (· + 1) hs),
      (count_adjoinTop U).trans hc, (deleted_adjoinTop U).trans hd⟩

end ChanPak
