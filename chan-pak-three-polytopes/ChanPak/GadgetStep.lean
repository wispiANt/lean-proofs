module

public import ChanPak.Euclidean
public import PaperLib.Order.Extension.LinearExtensionShuffle

@[expose] public section


/-! One-element transforms of the relative number of extensions (Chan–Pak, §8). -/
noncomputable section
open scoped Classical
open Order
namespace ChanPak.Step

inductive Nodes (P : Marked)
  | fresh
  | old (x : P.carrier)

open Nodes
variable {P : Marked}

def asOption (P : Marked) : Option P.carrier ≃ Nodes P where
  toFun | none => fresh | some x => old x
  invFun | fresh => none | old x => some x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype (Nodes P) := Fintype.ofEquiv _ (asOption P)
instance : Nonempty (Nodes P) := ⟨fresh⟩

def rel : Nodes P → Nodes P → Prop
  | fresh, fresh => True
  | fresh, old y => y ≠ P.mark
  | old _, fresh => False
  | old x, old y => x ≤ y

instance : PartialOrder (Nodes P) where
  le := rel
  le_refl a := by cases a <;> simp [rel]
  le_antisymm a b := by
    cases a <;> cases b <;> simp [rel]
    exact fun h k => le_antisymm h k
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [rel]
    · exact fun h k eq => h (P.minimal.eq_of_le (eq ▸ k))
    · exact fun h k => h.trans k

theorem fresh_min : IsMin (fresh : Nodes P) := by
  rintro (_|x) h
  · exact le_rfl
  · exact False.elim h

theorem old_min : IsMin (old P.mark : Nodes P) := by
  rintro (_|x) h
  · exact False.elim (h rfl)
  · exact P.minimal h

private theorem after_fresh (P : Marked) :
    linearExtensionCount {x : Nodes P // x ≠ fresh} = count P := by
  let e : P.carrier ≃o {x : Nodes P // x ≠ fresh} :=
    OrderIso.ofBijective (fun a => ⟨old a, by simp⟩)
      ⟨fun _ _ h => Nodes.old.inj (congrArg Subtype.val h), by
        rintro ⟨(_|a), h⟩
        · exact (h rfl).elim
        · exact ⟨a,rfl⟩⟩ (fun _ _ => Iff.rfl)
  exact e.linearExtensionCount_eq.symm

private theorem after_old (P : Marked) :
    linearExtensionCount {x : Nodes P // x ≠ old P.mark} = deleted P := by
  let A := {x : Nodes P // x ≠ old P.mark}
  let a : A := ⟨fresh, by simp⟩
  have ha : ∀ b : A, a ≤ b := by
    rintro ⟨(_|b), h⟩
    · exact le_rfl
    · exact fun eq => h (congrArg old eq)
  let e : Rest P ≃o {b : A // b ≠ a} :=
    OrderIso.ofBijective (fun x : Rest P => ⟨⟨old x.val,
      fun h => x.property (Nodes.old.inj h)⟩, fun h => by
        have k : old x.val = (fresh : Nodes P) := congrArg Subtype.val h
        cases k⟩)
      ⟨fun _ _ h => Subtype.ext (Nodes.old.inj (congrArg (fun b => b.val.val) h)), by
        rintro ⟨⟨(_|x), h⟩, k⟩
        · exact (k rfl).elim
        · exact ⟨⟨x, fun he => h (congrArg old he)⟩,rfl⟩⟩ (fun _ _ => Iff.rfl)
  exact (linearExtensionCount_subtype_ne_of_forall_le ha).trans e.linearExtensionCount_eq.symm

theorem total (P : Marked) : linearExtensionCount (Nodes P) = count P + deleted P := by
  have mins : {u : Nodes P | IsMin u}.toFinite.toFinset = {fresh,old P.mark} := by
    ext x
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      cases x with
      | fresh => exact Or.inl rfl
      | old x =>
        by_cases hx : x = P.mark
        · exact Or.inr (congrArg old hx)
        · exact (show False from h (b := fresh) hx).elim
    · rintro (rfl|rfl)
      · exact fresh_min
      · exact old_min
  rw [linearExtensionCount_eq_sum_isMin, mins, Finset.sum_insert (by simp),
    Finset.sum_singleton, after_fresh, after_old]

def keep (P : Marked) : Marked := ⟨Nodes P, old P.mark, old_min⟩
def switch (P : Marked) : Marked := ⟨Nodes P, fresh, fresh_min⟩

theorem size_keep (P : Marked) : size (keep P) = size P + 1 :=
  (Fintype.card_congr (asOption P)).symm.trans Fintype.card_option

theorem size_switch (P : Marked) : size (switch P) = size P + 1 := size_keep P

theorem ratio_keep (P : Marked) : ratio (keep P) = 1 + ratio P := by
  have h : (deleted P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (linearExtensionCount_pos (Rest P)).ne'
  rw [ratio, show count (keep P) = _ from total P, show deleted (keep P) = _ from after_old P,
    Nat.cast_add, add_div, div_self h, add_comm, ratio]

theorem ratio_switch (P : Marked) : ratio (switch P) = 1 + (ratio P)⁻¹ := by
  have h : (count P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (linearExtensionCount_pos P.carrier).ne'
  rw [ratio, show count (switch P) = _ from total P, show deleted (switch P) = _ from after_fresh P,
    Nat.cast_add, add_div, div_self h, ratio, inv_div]

end ChanPak.Step
