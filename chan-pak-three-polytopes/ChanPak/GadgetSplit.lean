module

public import ChanPak.GadgetStep

@[expose] public section


/-! Counting a poset by the two possible relative orders of a distinguished pair. -/
open scoped Classical
open Order
namespace ChanPak.Gadget
variable {X Y Z : Type} [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
  [Fintype X] [Fintype Y] [Fintype Z]

private def Respects (f : X ≃ Y) (e : Fin (Fintype.card X) ≃ X) : Prop :=
  (e.trans f).IsLinearExtension

omit [PartialOrder X] in
private theorem count_respects (f : X ≃ Y) :
    Fintype.card {e // Respects f e} = linearExtensionCount Y := by
  have h : Fintype.card X = Fintype.card Y := Fintype.card_congr f
  rw [linearExtensionCount_eq_card]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.equivCongr (finCongr h) f) ?_
  intro e
  change (e.trans f).IsLinearExtension ↔ ((finCongr h).symm.trans (e.trans f)).IsLinearExtension
  rw [Equiv.isLinearExtension_iff_monotone_symm, Equiv.isLinearExtension_iff_monotone_symm]
  exact Iff.rfl

omit [Fintype Y] in
private theorem respects_iff (f : X ≃ Y) (a b : X) (h : f a ≤ f b)
    (hm : Monotone f) (hs : ∀ x y, f x ≤ f y → x ≤ y ∨ (x ≤ a ∧ b ≤ y))
    (e : Fin (Fintype.card X) ≃ X) :
    Respects f e ↔ e.IsLinearExtension ∧ e.symm a ≤ e.symm b := by
  change (e.trans f).IsLinearExtension ↔ _
  constructor
  · intro he
    refine ⟨fun _ _ hxy => he (hm hxy), ?_⟩
    simpa using he.symm_le_of_le h
  · rintro ⟨he, hab⟩ i j hij
    rcases hs (e i) (e j) hij with h' | ⟨h₁,h₂⟩
    · exact he h'
    · simpa using (he.symm_le_of_le h₁).trans (hab.trans (he.symm_le_of_le h₂))

theorem split_count (f : X ≃ Y) (g : X ≃ Z) (a b : X) (hne : a ≠ b)
    (hf : f a ≤ f b) (hg : g b ≤ g a)
    (mf : Monotone f) (mg : Monotone g)
    (sf : ∀ x y, f x ≤ f y → x ≤ y ∨ (x ≤ a ∧ b ≤ y))
    (sg : ∀ x y, g x ≤ g y → x ≤ y ∨ (x ≤ b ∧ a ≤ y)) :
    linearExtensionCount X = linearExtensionCount Y + linearExtensionCount Z := by
  have h1 := respects_iff f a b hf mf sf
  have h2 := respects_iff g b a hg mg sg
  have hd : Disjoint (Respects f) (Respects g) := by
    intro r h k
    exact fun e he => hne (e.symm.injective (le_antisymm ((h1 e).mp (h e he)).2
      ((h2 e).mp (k e he)).2))
  rw [← count_respects f, ← count_respects g, ← Fintype.card_subtype_or_disjoint _ _ hd,
    linearExtensionCount_eq_card]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun e => ?_)
  rw [h1,h2,← and_or_left]
  exact (and_iff_left (le_total _ _)).symm

end ChanPak.Gadget
